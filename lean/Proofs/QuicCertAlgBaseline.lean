import Expected.QuicCertAlgBaseline
import Std.Tactic.BVDecide

namespace Quic.CertAlg
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)

theorem completed {profile : Profile} (m : Model profile)
    (status : Results m fun _ _ t => m.status t = 0)
    (output : Output m) (footprint : TraceFootprint m) (abi : Results m m.abi)
    (bounded : Bounded m)
    (exactTrace : ∀ l s t trace, m.entry l s → m.run l s trace t → trace = m.trace (m.key l s))
    (internal : Interaction m) :
    Equal (requirements m) := by
  have loading : Quic.Put24.Contract.LoadPreserved profile := by
    intro load
    rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc,
      BitVec.add_comm load.slide _, ← BitVec.add_assoc, load.linkedTarget]
  have rollback : Results m fun _ s t => m.status t ≠ 0 → m.before t = m.before s :=
    fun l s t h run failed => False.elim (failed (status l s t h run))
  have independent : Independent m := by
    intro l s t l' s' t' h h' eq run run'
    exact (output l s t h run).1.trans <| (congrArg (fun p => (reference p.bytes).2) eq).trans <|
      (output l' s' t' h' run').1.symm
  have traceEqual : PublicTrace m := by
    intro l s t l' s' t' trace trace' h h' eq run run'
    exact (exactTrace l s t trace h run).trans <| (congrArg m.trace eq).trans <|
      (exactTrace l' s' t' trace' h' run').symm
  have timing : PublicTiming m := by
    intro charge l s t l' s' t' trace trace' h h' eq run run'
    rw [traceEqual l s t l' s' t' trace trace' h h' eq run run']
  exact ⟨status, status, output, independent, rollback, status,
    footprint, ⟨footprint, internal⟩, ⟨bounded, internal⟩, internal, internal,
    internal, internal, internal, ⟨loading, abi⟩, ⟨footprint, internal⟩,
    internal, bounded, ⟨bounded, internal⟩, output, traceEqual, traceEqual, timing,
    output, timing, internal, ⟨rollback, internal⟩, internal, internal⟩

end Quic.CertAlg

namespace Quic.CertAlg
open Quic.Baseline
open Quic.Put24.Contract (Profile)

theorem slice_length (read : Address → BitVec 8) (p : Address) (n : Nat) :
    (slice read p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [slice, ih]

def routeKind : Route → BitVec 64
  | .p256 => 1
  | .ed => 2
  | _ => 0

theorem routeValue (bytes : List UInt8) :
    requiredKind bytes = routeKind (route bytes) := by
  by_cases hp : bytes = p256Content
  · subst bytes
    decide
  by_cases he : bytes = edContent
  · subst bytes
    decide
  simp only [requiredKind, hp, he, if_false]
  have mismatch {n : Nat} {target : List UInt8}
      (hne : bytes ≠ target) (head : bytes.take n = target.take n) :
      bytes.drop n ≠ target.drop n := by
    intro tail
    apply hne
    calc
      bytes = bytes.take n ++ bytes.drop n := (List.take_append_drop _ _).symm
      _ = target := by rw [head, tail, List.take_append_drop]
  unfold route
  split
  · split
    · rfl
    · rename_i h
      simp only [if_pos (mismatch hp (by simpa using h)), routeKind]
  · split
    · split
      · rfl
      · rename_i h
        simp only [if_pos (mismatch he (by simpa using h)), routeKind]
    · rfl

def oidWithin : Route → Nat → Nat → Prop
  | .wrongLength, _, _ => False
  | .p256Head, i, w => i + w ≤ 10
  | .p256Tail, i, w => i + w ≤ 10
  | .p256, i, w => i + w ≤ 10
  | .edHead, i, w => i + w ≤ 5
  | .edTail, i, w => i + w ≤ 5
  | .ed, i, w => i + w ≤ 5

instance (r : Route) (i w : Nat) : Decidable (oidWithin r i w) := by
  cases r <;> unfold oidWithin <;> infer_instance

theorem oidFits (p : Public) (len : p.bytes.length = p.extent) (i w : Nat)
    (inRoute : oidWithin (route p.bytes) i w) : i + w ≤ p.extent := by
  unfold route at inRoute
  split at inRoute
  · rename_i h
    split at inRoute
    · simpa [oidWithin, ← len, h] using inRoute
    · split at inRoute <;> simpa [oidWithin, ← len, h] using inRoute
  · split at inRoute
    · rename_i h
      split at inRoute
      · simpa [oidWithin, ← len, h] using inRoute
      · split at inRoute <;> simpa [oidWithin, ← len, h] using inRoute
    · exact False.elim inRoute

theorem address_nat_inside (base : Address) (size i : Nat) (valid : (region base size).Valid)
    (h : i < size) : (address base i).toNat = base.toNat + i := by
  change base.toNat + size ≤ 2^64 at valid
  unfold address
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
  exact Nat.mod_eq_of_lt (by omega)

theorem address_inside (base : Address) (size i : Nat) (valid : (region base size).Valid)
    (h : i < size) : (region base size).Contains (address base i) := by
  change base.toNat ≤ (address base i).toNat ∧ (address base i).toNat < base.toNat + size
  rw [address_nat_inside base size i valid h]
  omega

def ApprovedSite (profile : Profile) (offsets : List Nat) (r : Route) (site : Nat × Location) :
    Prop :=
  site.1 ∈ offsets ∧ site.1 < imageExtent profile ∧
  match site.2 with
  | .oid i w => 0 < w ∧ oidWithin r i w
  | .returnWord => profile.stack = 8
  | _ => True

instance (p : Profile) (offsets : List Nat) (r : Route) (site : Nat × Location) :
    Decidable (ApprovedSite p offsets r site) := by
  unfold ApprovedSite
  cases site.2 <;> infer_instance

theorem approved_observation {profile : Profile} {offsets : List Nat}
    (p : Public) (g : EntryGeometry profile p) (loc : Nat × Location)
    (approved : ApprovedSite profile offsets (route p.bytes) loc) :
    (region p.entry (imageExtent profile)).Contains (observedAt p loc).pc ∧
      AllowsRead profile p (observedAt p loc).read ∧
      AllowsWrite p (observedAt p loc).write ∧
      (observedAt p loc).pc ∈ offsets.map (address p.entry) := by
  obtain ⟨ordinary, code, location⟩ := approved
  have pc : (observedAt p loc).pc = address p.entry loc.1 := by
    rcases loc with ⟨_, place⟩
    cases place <;> rfl
  refine ⟨pc ▸ address_inside p.entry _ _ g.codeValid code, ?_, ?_,
    pc ▸ List.mem_map.mpr ⟨loc.1, ordinary, rfl⟩⟩
  · rcases loc with ⟨offset, place⟩
    cases place with
    | none => trivial
    | output => trivial
    | count => exact Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩
    | returnWord =>
      apply Or.inr
      apply Or.inr
      change p.stack.toNat ≤ p.stack.toNat ∧ p.stack.toNat + 8 ≤ p.stack.toNat + profile.stack
      rw [show profile.stack = 8 from location]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | oid i w =>
      obtain ⟨positive, valid⟩ := location
      have fit := oidFits p g.extentExact i w valid
      have hi := address_nat_inside p.span p.extent i g.spanValid (by omega)
      apply Or.inr
      apply Or.inl
      change p.span.toNat ≤ (address p.span i).toNat ∧
        (address p.span i).toNat + w ≤ p.span.toNat + p.extent
      omega
  · rcases loc with ⟨offset, place⟩
    cases place <;> first | trivial | exact ⟨Nat.le_refl _, Nat.le_refl _⟩

end Quic.CertAlg

namespace Quic.CertAlg

open Quic.Baseline (Address)

def pack : List UInt8 → BitVec 64
  | [] => 0
  | b :: bs => (pack bs <<< 8) ||| b.toBitVec.zeroExtend 64

theorem pack_high (bytes : List UInt8) (i : Nat) (h : 8 * bytes.length ≤ i) :
    (pack bytes).getLsbD i = false := by
  induction bytes generalizing i with
  | nil => simp [pack]
  | cons b tail ih =>
    have step : 8 * tail.length ≤ i - 8 := by simp at h; omega
    simp [pack, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show ¬ i < 8 by simp at h; omega, ih _ step,
      BitVec.getLsbD_of_ge b.toBitVec i (by simp at h; omega)]

theorem pack_eq {a b : List UInt8} (hl : a.length = b.length) (hc : a.length ≤ 8) :
    pack a = pack b ↔ a = b := by
  refine ⟨?_, fun e => congrArg pack e⟩
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      intro packed
      have head : x = y := by
        apply UInt8.toBitVec_inj.mp
        have compare := congrArg (fun v : BitVec 64 => v.setWidth 8) packed
        change (((pack xs <<< 8) ||| x.toBitVec.zeroExtend 64).setWidth 8) =
          (((pack ys <<< 8) ||| y.toBitVec.zeroExtend 64).setWidth 8) at compare
        have low (w : BitVec 64) (x : BitVec 8) :
            ((w <<< 8) ||| x.zeroExtend 64).setWidth 8 = x := by bv_decide
        simpa only [low] using compare
      have tail : pack xs = pack ys := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        by_cases limit : i < 56
        · have cmp := congrArg (fun v : BitVec 64 => v.getLsbD (i + 8)) packed
          simp [pack, show i + 8 < 64 by omega] at cmp
          exact cmp
        · have lx : 8 * xs.length ≤ i := by simp at hc; omega
          have ly : 8 * ys.length ≤ i := by simp at hl; omega
          rw [pack_high _ _ lx, pack_high _ _ ly]
      have eq := ih (by simpa using hl) (by simp at hc; omega) tail
      rw [head, eq]

theorem slice_take (read : Address → BitVec 8) (p : Address) (n k : Nat) (fit : k ≤ n) :
    (slice read p n).take k = slice read p k := by
  induction k generalizing p n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [slice, List.take_succ_cons]
      rw [ih _ _ (by omega)]

theorem slice_drop (read : Address → BitVec 8) (p : Address) (n k : Nat) (fit : k ≤ n) :
    (slice read p n).drop k = slice read (address p k) (n - k) := by
  induction k generalizing p n with
  | zero => simp [address]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [slice, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
      rw [ih _ _ (by omega)]
      congr 1
      simp [address, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]

theorem slice_compare (read : Address → BitVec 8) (base : Address) (n : Nat)
    (target : List UInt8) (len : target.length = n) (fit : n ≤ 8) :
    pack (slice read base n) = pack target ↔ slice read base n = target :=
  pack_eq (by rw [slice_length, len]) (by rw [slice_length]; exact fit)

end Quic.CertAlg

namespace Quic.CertAlg

open Quic.Baseline (Address)

def wordRoute (n : Nat) (p256Head p256Tail edHead edTail : BitVec 64) : Route :=
  if n = 10 then
    if p256Head ≠ 0x043dce48862a0806 then .p256Head
    else if p256Tail ≠ 0x0203 then .p256Tail else .p256
  else if n = 5 then
    if edHead ≠ 0x652b0306 then .edHead
    else if edTail ≠ 0x70 then .edTail else .ed
  else .wrongLength

theorem slice_route (read : Address → BitVec 8) (p : Address) (n : Nat) :
    route (slice read p n) = wordRoute n
      (pack (slice read p 8)) (pack (slice read (address p 8) 2))
      (pack (slice read p 4)) (pack (slice read (address p 4) 1)) := by
  unfold route wordRoute
  rw [slice_length]
  by_cases h10 : n = 10
  · rw [if_pos h10, if_pos h10, slice_take _ _ _ _ (by omega), slice_drop _ _ _ _ (by omega)]
    have head := slice_compare read p 8 (p256Content.take 8) (by decide) (by decide)
    have tail := slice_compare read (address p 8) 2 (p256Content.drop 8) (by decide) (by decide)
    rw [show n - 8 = 2 by omega]
    change _ = (if pack (slice read p 8) ≠ pack (p256Content.take 8) then Route.p256Head
      else if pack (slice read (address p 8) 2) ≠ pack (p256Content.drop 8) then Route.p256Tail else Route.p256)
    by_cases h : slice read p 8 = p256Content.take 8
    · rw [if_neg (not_not_intro h), if_neg (not_not_intro (head.mpr h))]
      by_cases t : slice read (address p 8) 2 = p256Content.drop 8
      · rw [if_neg (not_not_intro t), if_neg (not_not_intro (tail.mpr t))]
      · rw [if_pos t, if_pos (fun e => t (tail.mp e))]
    · rw [if_pos h, if_pos (fun e => h (head.mp e))]
  rw [if_neg h10, if_neg h10]
  by_cases h5 : n = 5
  · rw [if_pos h5, if_pos h5, slice_take _ _ _ _ (by omega), slice_drop _ _ _ _ (by omega)]
    have head := slice_compare read p 4 (edContent.take 4) (by decide) (by decide)
    have tail := slice_compare read (address p 4) 1 (edContent.drop 4) (by decide) (by decide)
    rw [show n - 4 = 1 by omega]
    change _ = (if pack (slice read p 4) ≠ pack (edContent.take 4) then Route.edHead
      else if pack (slice read (address p 4) 1) ≠ pack (edContent.drop 4) then Route.edTail else Route.ed)
    by_cases h : slice read p 4 = edContent.take 4
    · rw [if_neg (not_not_intro h), if_neg (not_not_intro (head.mpr h))]
      by_cases t : slice read (address p 4) 1 = edContent.drop 4
      · rw [if_neg (not_not_intro t), if_neg (not_not_intro (tail.mpr t))]
      · rw [if_pos t, if_pos (fun e => t (tail.mp e))]
    · rw [if_pos h, if_pos (fun e => h (head.mp e))]
  rw [if_neg h5, if_neg h5]

end Quic.CertAlg
