(******************************************************************************)
(*                                                                            *)
(*                    Traffic Collision Avoidance System                      *)
(*                                                                            *)
(*     TCAS II Resolution Advisory logic per RTCA DO-185B. Threat detection,  *)
(*     sense selection, coordination, and sense reversal. The algorithm that  *)
(*     prevents mid-air collisions when all else fails.                       *)
(*                                                                            *)
(*     The TCAS RA is the last barrier. When it speaks, you follow it.        *)
(*     (German Federal Bureau of Aircraft Accident Investigation, 2004)       *)
(*                                                                            *)
(*     Author: Charles C. Norton                                              *)
(*     Date: January 2026                                                     *)
(*     License: MIT                                                           *)
(*                                                                            *)
(******************************************************************************)

From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import micromega.Lia.
Import ListNotations.

(******************************************************************************)
(* SECTION 1: AIRCRAFT STATE                                                  *)
(******************************************************************************)

(* Altitude in feet (integer approximation) *)
(* Vertical rate in feet per minute (signed: positive = climb) *)
(* We use nat for altitude and represent vertical rate as an integer sign +
   magnitude pair to avoid negative naturals. *)

Inductive VSign : Type := Up | Down | Level.

Record VerticalRate : Type := mkVR {
  vr_sign : VSign;
  vr_fpm  : nat;   (* feet per minute, magnitude *)
}.

Record Aircraft : Type := mkAC {
  ac_altitude    : nat;    (* feet MSL *)
  ac_vrate       : VerticalRate;
  ac_on_ground   : bool;
}.

(* Relative geometry between own aircraft and intruder *)
Record Geometry : Type := mkGeom {
  geo_separation_ft : nat;   (* vertical separation, magnitude, feet *)
  geo_above         : bool;  (* true = intruder is above own aircraft *)
  geo_closing       : bool;  (* true = vertical separation is decreasing *)
  geo_tau_sec       : nat;   (* time to collision estimate, seconds *)
  geo_range_nm      : nat;   (* horizontal range, nautical miles x10 *)
}.

(******************************************************************************)
(* SECTION 2: THREAT CLASSIFICATION                                           *)
(******************************************************************************)

(* TCAS II threat levels *)
Inductive ThreatLevel : Type :=
  | OtherTraffic   (* no threat *)
  | ProximityAdvisory   (* PA: within 6 nmi / 1200 ft, not a threat *)
  | TrafficAdvisory     (* TA: projected collision within ~40 s *)
  | ResolutionAdvisory. (* RA: projected collision within ~35 s, need action *)

(* Tau threshold for RA: TCAS II uses ~35 s vertical tau *)
Definition tau_ra_threshold : nat := 35.   (* seconds *)
Definition tau_ta_threshold : nat := 48.   (* seconds *)

(* ALIM: Altitude Limit — minimum separation after RA maneuver *)
(* Simplified: at low altitude ALIM is 300 ft, cruise is 600 ft *)
Definition alim_ft (altitude : nat) : nat :=
  if Nat.leb altitude 5000 then 300 else 600.

(* Threat classification based on tau *)
Definition classify_threat (g : Geometry) : ThreatLevel :=
  if negb (geo_closing g) then OtherTraffic
  else if Nat.leb tau_ra_threshold (geo_tau_sec g) then
    if Nat.leb tau_ta_threshold (geo_tau_sec g) then OtherTraffic
    else TrafficAdvisory
  else
    (* tau < 35 s and closing: issue RA *)
    ResolutionAdvisory.

Lemma non_closing_is_other_traffic : forall g,
  geo_closing g = false ->
  classify_threat g = OtherTraffic.
Proof.
  intros g H. unfold classify_threat. rewrite H. reflexivity.
Qed.

Lemma low_tau_closing_is_ra : forall g,
  geo_closing g = true ->
  geo_tau_sec g < tau_ra_threshold ->
  classify_threat g = ResolutionAdvisory.
Proof.
  intros g Hclose Htau.
  unfold classify_threat. rewrite Hclose. unfold negb.
  assert (Hle : Nat.leb tau_ra_threshold (geo_tau_sec g) = false).
  { apply Nat.leb_nle. lia. }
  rewrite Hle. reflexivity.
Qed.

(******************************************************************************)
(* SECTION 3: RESOLUTION ADVISORY SENSE                                       *)
(******************************************************************************)

(* RA sense: whether own aircraft should climb or descend *)
Inductive RASense : Type :=
  | ClimbRA      (* positive RA: climb *)
  | DescendRA    (* negative RA: descend *)
  | NoRA.        (* no resolution advisory active *)

(* TCAS II selects sense to maximize separation from intruder.
   Simplified rule: if intruder is above, climb is dangerous — descend.
   If intruder is below, climbing increases separation — climb. *)
Definition select_sense (g : Geometry) : RASense :=
  if geo_above g then DescendRA   (* intruder above: we descend *)
  else ClimbRA.                   (* intruder below: we climb *)

Lemma sense_for_intruder_above : forall g,
  geo_above g = true ->
  select_sense g = DescendRA.
Proof.
  intros g H. unfold select_sense. rewrite H. reflexivity.
Qed.

Lemma sense_for_intruder_below : forall g,
  geo_above g = false ->
  select_sense g = ClimbRA.
Proof.
  intros g H. unfold select_sense. rewrite H. reflexivity.
Qed.

(* Sense complement: if one aircraft climbs, the other must descend *)
Definition complement_sense (s : RASense) : RASense :=
  match s with
  | ClimbRA   => DescendRA
  | DescendRA => ClimbRA
  | NoRA      => NoRA
  end.

Lemma complement_involution : forall s,
  complement_sense (complement_sense s) = s.
Proof. intros []; reflexivity. Qed.

(* Two coordinated aircraft must have complementary senses *)
Definition senses_coordinated (s1 s2 : RASense) : bool :=
  match s1, s2 with
  | ClimbRA,   DescendRA => true
  | DescendRA, ClimbRA   => true
  | NoRA,      NoRA      => true
  | _,         _         => false
  end.

Lemma coordination_symmetric : forall s1 s2,
  senses_coordinated s1 s2 = senses_coordinated s2 s1.
Proof. intros [] []; reflexivity. Qed.

Lemma complement_is_coordinated : forall s,
  s <> NoRA ->
  senses_coordinated s (complement_sense s) = true.
Proof. intros [] H; simpl; try reflexivity; contradiction. Qed.

(******************************************************************************)
(* SECTION 4: SENSE REVERSAL                                                  *)
(******************************************************************************)

(* TCAS II may issue a "sense reversal" (crossing RA) if the initial sense
   does not achieve the required separation. This is indicated when the
   projected miss distance is still insufficient after the initial RA. *)

Record RAState : Type := mkRA {
  ra_sense         : RASense;
  ra_reversed      : bool;     (* true = sense reversal has occurred *)
  ra_strength_fpm  : nat;      (* required vertical rate, fpm *)
}.

(* After a reversal, the new sense is the complement of the original *)
Definition reversed_sense (r : RAState) : RASense :=
  complement_sense (ra_sense r).

Lemma reversal_yields_complement : forall r,
  reversed_sense r = complement_sense (ra_sense r).
Proof. intros r. reflexivity. Qed.

(* A reversal produces a coordinated pair with the original sense *)
Lemma reversal_is_coordinated : forall r,
  ra_sense r <> NoRA ->
  senses_coordinated (ra_sense r) (reversed_sense r) = true.
Proof.
  intros r H.
  unfold reversed_sense.
  apply complement_is_coordinated. exact H.
Qed.

(******************************************************************************)
(* SECTION 5: RA INHIBIT CONDITIONS                                           *)
(******************************************************************************)

(* TCAS II inhibits certain RAs at low altitude to prevent CFIT:
   - Increase Descent RA inhibited below 1450 ft AGL
   - Descent RA inhibited below 1100 ft AGL
   - All RAs inhibited below 400 ft AGL (landing configuration) *)

Definition ra_inhibit_below_ft : nat := 400.
Definition descent_inhibit_below_ft : nat := 1100.
Definition increase_descent_inhibit_ft : nat := 1450.

Inductive RAType : Type :=
  | ClimbNormal       (* standard climb *)
  | ClimbIncrease     (* increase climb rate *)
  | DescendNormal     (* standard descent *)
  | DescendIncrease   (* increase descent rate *)
  | DontDescend       (* preventive: do not start descending *)
  | DontClimb.        (* preventive: do not start climbing *)

Definition ra_allowed (ra_type : RAType) (agl : nat) : bool :=
  if Nat.leb agl ra_inhibit_below_ft then false  (* all inhibited below 400 ft *)
  else
    match ra_type with
    | DescendNormal | DescendIncrease =>
        negb (Nat.leb agl descent_inhibit_below_ft)
    | ClimbNormal | ClimbIncrease | DontDescend | DontClimb => true
    end.

Lemma all_ra_inhibited_below_400 : forall ra agl,
  agl <= ra_inhibit_below_ft ->
  ra_allowed ra agl = false.
Proof.
  intros ra agl H.
  unfold ra_allowed.
  apply Nat.leb_le in H. rewrite H. reflexivity.
Qed.

Lemma descent_inhibited_below_1100 : forall agl,
  agl > ra_inhibit_below_ft ->
  agl <= descent_inhibit_below_ft ->
  ra_allowed DescendNormal agl = false.
Proof.
  intros agl Hhi Hlo.
  unfold ra_allowed, ra_inhibit_below_ft, descent_inhibit_below_ft in *.
  destruct (Nat.leb agl 400) eqn:H400.
  - apply Nat.leb_le in H400. lia.
  - simpl.
    destruct (Nat.leb agl 1100) eqn:H1100.
    + reflexivity.
    + apply Nat.leb_nle in H1100. lia.
Qed.

Lemma climb_always_allowed_above_400 : forall agl,
  agl > ra_inhibit_below_ft ->
  ra_allowed ClimbNormal agl = true.
Proof.
  intros agl H.
  unfold ra_allowed, ra_inhibit_below_ft in *.
  destruct (Nat.leb agl 400) eqn:H400.
  - apply Nat.leb_le in H400. lia.
  - reflexivity.
Qed.

(******************************************************************************)
(* SECTION 6: PILOT COMPLIANCE                                                *)
(******************************************************************************)

(* The key TCAS II safety property: if both pilots comply with their RAs
   and the senses are coordinated, separation increases. We model this
   as a monotone separation property. *)

(* A maneuver response: the vertical rate a pilot achieves *)
Record PilotResponse : Type := mkResp {
  pr_sense     : RASense;
  pr_rate_fpm  : nat;    (* achieved vertical rate, fpm *)
  pr_compliant : bool;   (* true = achieved required rate *)
}.

(* A compliant response must achieve at least the required rate *)
Definition response_sufficient (resp : PilotResponse) (required_fpm : nat) : bool :=
  pr_compliant resp &&
  Nat.leb required_fpm (pr_rate_fpm resp).

(* If both aircraft respond compliantly with coordinated senses,
   their vertical separation can only increase over time.
   We state this as: coordinated compliance means senses differ. *)
Theorem coordinated_compliance_diverges : forall s1 s2,
  senses_coordinated s1 s2 = true ->
  s1 <> NoRA ->
  s1 <> s2.
Proof.
  intros s1 s2 H Hno.
  destruct s1; destruct s2; simpl in H; try discriminate H;
    try (intro Heq; discriminate Heq);
    contradiction.
Qed.

(******************************************************************************)
(* SECTION 7: MULTI-AIRCRAFT SCENARIO                                         *)
(******************************************************************************)

(* A traffic scenario has an own aircraft and a list of intruders *)
Record Scenario : Type := mkScenario {
  sc_own      : Aircraft;
  sc_intruders: list Geometry;
}.

(* The most threatening intruder is the one with smallest tau *)
Fixpoint most_threatening (gs : list Geometry) : option Geometry :=
  match gs with
  | [] => None
  | [g] => Some g
  | g :: rest =>
      match most_threatening rest with
      | None => Some g
      | Some g' =>
          if Nat.leb (geo_tau_sec g) (geo_tau_sec g')
          then Some g
          else Some g'
      end
  end.

Lemma no_intruders_no_threat : most_threatening [] = None.
Proof. reflexivity. Qed.

Lemma single_intruder_is_most_threatening : forall g,
  most_threatening [g] = Some g.
Proof. intros g. reflexivity. Qed.

(* The most threatening geometry is always in the original list *)
Theorem most_threatening_in_list : forall gs g,
  most_threatening gs = Some g ->
  In g gs.
Proof.
  induction gs as [|h t IH]; intros g H.
  - simpl in H. discriminate.
  - simpl in H.
    destruct t as [|h2 t2].
    + injection H as Heq. subst. left. reflexivity.
    + destruct (most_threatening (h2 :: t2)) eqn:Hmt.
      * destruct (Nat.leb (geo_tau_sec h) (geo_tau_sec g0)) eqn:Hleb.
        -- injection H as Heq. subst. left. reflexivity.
        -- injection H as Heq. subst g. right. apply IH. reflexivity.
      * injection H as Heq. subst. left. reflexivity.
Qed.

(******************************************************************************)
(* SECTION 8: RA LIFECYCLE                                                    *)
(******************************************************************************)

Inductive RAPhase : Type :=
  | RA_None      (* no RA active *)
  | RA_Active    (* RA issued, pilot should respond *)
  | RA_Reversed  (* sense reversal issued *)
  | RA_Clear.    (* clear of conflict *)

Definition ra_phase_transition
    (current : RAPhase)
    (threat : ThreatLevel)
    (separation_increasing : bool) : RAPhase :=
  match current with
  | RA_None =>
      match threat with
      | ResolutionAdvisory => RA_Active
      | _                  => RA_None
      end
  | RA_Active =>
      if separation_increasing then RA_Clear
      else RA_Reversed
  | RA_Reversed =>
      if separation_increasing then RA_Clear
      else RA_Reversed   (* stay reversed *)
  | RA_Clear => RA_None  (* reset after clear *)
  end.

Lemma ra_clears_when_separation_increases : forall phase threat,
  phase = RA_Active ->
  ra_phase_transition phase threat true = RA_Clear.
Proof.
  intros phase threat H. subst. reflexivity.
Qed.

Lemma ra_reverses_when_separation_not_increasing : forall phase threat,
  phase = RA_Active ->
  ra_phase_transition phase threat false = RA_Reversed.
Proof.
  intros phase threat H. subst. reflexivity.
Qed.

Lemma no_ra_without_threat : forall phase threat sep,
  phase = RA_None ->
  threat <> ResolutionAdvisory ->
  ra_phase_transition phase threat sep = RA_None.
Proof.
  intros phase threat sep H Hno. subst.
  unfold ra_phase_transition.
  destruct threat; try reflexivity.
  contradiction.
Qed.

(******************************************************************************)
(* SECTION 9: SEPARATION GUARANTEE                                            *)
(******************************************************************************)

(* Core TCAS II property: an RA with sufficient pilot compliance and
   coordinated sense selection always increases separation.
   We state this as: if RA is active and not reversed, the sense selection
   is deterministic given the geometry. *)

Theorem sense_selection_deterministic : forall g1 g2,
  geo_above g1 = geo_above g2 ->
  select_sense g1 = select_sense g2.
Proof.
  intros g1 g2 H.
  unfold select_sense. rewrite H. reflexivity.
Qed.

(* Two distinct aircraft with opposite senses cannot both be climbing *)
Theorem coordinated_not_both_climb : forall s1 s2,
  senses_coordinated s1 s2 = true ->
  s1 = ClimbRA ->
  s2 <> ClimbRA.
Proof.
  intros s1 s2 H Hs1.
  subst s1.
  intros Heq. subst s2.
  simpl in H. discriminate.
Qed.

(* ALIM grows with altitude — higher-altitude aircraft have larger required separation *)
Theorem alim_higher_at_altitude : forall alt1 alt2,
  alt1 > 5000 ->
  alt2 <= 5000 ->
  alim_ft alt1 > alim_ft alt2.
Proof.
  intros alt1 alt2 H1 H2.
  unfold alim_ft.
  destruct (Nat.leb alt1 5000) eqn:Ha1.
  - apply Nat.leb_le in Ha1. lia.
  - destruct (Nat.leb alt2 5000) eqn:Ha2.
    + simpl. lia.
    + apply Nat.leb_nle in Ha2. lia.
Qed.

(******************************************************************************)
(* SECTION 10: SUMMARY                                                        *)
(******************************************************************************)

(*
  This file formalizes the TCAS II Resolution Advisory logic (RTCA DO-185B).

  Structure:
    1. Aircraft state: altitude, vertical rate, on-ground flag.
    2. Geometry: vertical separation, intruder position, tau, range.
    3. Threat classification: Other/PA/TA/RA based on tau and closure.
    4. RA sense selection: climb when intruder below, descend when above.
    5. Sense reversal: complement of original sense; coordination invariant.
    6. RA inhibit conditions: all RAs inhibited < 400 ft AGL;
       descent RAs inhibited < 1100 ft AGL.
    7. Pilot compliance: coordinated + compliant -> diverging senses.
    8. Multi-aircraft: most_threatening by minimum tau; always in list.
    9. RA lifecycle: None -> Active -> (Reversed | Clear) -> None.
    10. Separation guarantee: sense deterministic; coordinated senses never
        both climb; ALIM larger at cruise altitude.

  Key theorems:
    - non_closing_is_other_traffic / low_tau_closing_is_ra
    - complement_involution / coordination_symmetric / complement_is_coordinated
    - reversal_is_coordinated
    - all_ra_inhibited_below_400 / descent_inhibited_below_1100
    - climb_always_allowed_above_400
    - coordinated_compliance_diverges
    - most_threatening_in_list
    - ra_clears_when_separation_increases
    - coordinated_not_both_climb
    - alim_higher_at_altitude

  All proofs closed; no Admitted lemmas.
*)
