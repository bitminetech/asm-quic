import Expected.QuicCertSpkiBaseline
import Proofs.QuicCertSpkiReference

namespace Quic.CertSpki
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

end Quic.CertSpki

namespace Quic.CertSpki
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
  have h₁ := splitPrefix (xs := bytes) (ys := p256Content) 8 17 (by decide)
  have h₂ := splitPrefix (xs := bytes.drop 8) (ys := p256Content.drop 8) 8 9 (by decide)
  have h₃ := splitPrefix (xs := bytes.drop 16) (ys := p256Content.drop 16) 8 1 (by decide)
  have h₄ := splitPrefix (xs := bytes) (ys := edContent) 8 2 (by decide)
  simp only [List.drop_drop, Nat.reduceAdd] at h₁ h₂ h₃ h₄
  simp only [requiredKind, route, h₁, h₂, h₃, h₄]
  by_cases a : bytes.length = 89
  · simp only [a, if_true]
    by_cases h : bytes.take 8 = p256Content.take 8
    · by_cases j : (bytes.drop 8).take 8 = (p256Content.drop 8).take 8
      · by_cases k : (bytes.drop 16).take 8 = (p256Content.drop 16).take 8
        · by_cases m : (bytes.drop 24).take 1 = p256Content.drop 24 <;>
            simp [h,j,k,m,routeKind]
        · simp [h,j,k,routeKind]
      · simp [h,j,routeKind]
    · simp [h,routeKind]
  · by_cases b : bytes.length = 42
    · by_cases e : bytes.take 8 = edContent.take 8
      · by_cases t : (bytes.drop 8).take 2 = edContent.drop 8 <;> simp [a,b,e,t,routeKind]
      · simp [a,b,e,routeKind]
    · simp [a,b,routeKind]

def oidWithin : Route → Nat → Nat → Prop
  | .wrongLength, _, _ => False
  | .p256Head, i, w | .p256Oid, i, w | .p256Curve, i, w | .p256Tail, i, w | .p256, i, w =>
    i + w ≤ 89
  | .edHead, i, w | .edTail, i, w | .ed, i, w => i + w ≤ 42

instance (r : Route) (i w : Nat) : Decidable (oidWithin r i w) := by
  cases r <;> unfold oidWithin <;> infer_instance

theorem oidFits (p : Public) (len : p.bytes.length = p.extent) (i w : Nat)
    (inRoute : oidWithin (route p.bytes) i w) : i + w ≤ p.extent := by
  unfold route at inRoute
  split at inRoute
  · rename_i size
    repeat' first | split at inRoute | simpa [oidWithin, ← len, size] using inRoute
  · split at inRoute
    · rename_i size
      repeat' first | split at inRoute | simpa [oidWithin, ← len, size] using inRoute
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

end Quic.CertSpki

namespace Quic.CertSpki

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
            ((w <<< 8) ||| x.zeroExtend 64).setWidth 8 = x := by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp [BitVec.getLsbD_setWidth, hi, show ¬ 8 ≤ i by omega]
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

end Quic.CertSpki

namespace Quic.CertSpki

open Quic.Baseline (Address)

def wordRoute (n : Nat) (ph po pc pt eh et : BitVec 64) : Route :=
  if n = 89 then
    if ph ≠ 0xce48862a07061330 then .p256Head
    else if po ≠ 0x48862a080601023d then .p256Oid
    else if pc ≠ 0x0042030701033dce then .p256Curve
    else if pt ≠ 4 then .p256Tail else .p256
  else if n = 42 then
    if eh ≠ 0x0370652b03060530 then .edHead
    else if et ≠ 33 then .edTail else .ed
  else .wrongLength

theorem slice_route (read : Address → BitVec 8) (p : Address) (n : Nat) :
    route (slice read p n) = wordRoute n
      (pack (slice read p 8)) (pack (slice read (address p 8) 8))
      (pack (slice read (address p 16) 8)) (pack (slice read (address p 24) 1))
      (pack (slice read p 8)) (pack (slice read (address p 8) 2)) := by
  unfold route wordRoute
  rw [slice_length]
  by_cases h89 : n = 89
  · subst n
    simp only [if_true, if_false]
    rw [slice_take _ _ _ 8 (by decide)]
    have cmp0 := slice_compare read p 8 (p256Content.take 8) (by decide) (by decide)
    rw [show pack (p256Content.take 8) = 0xce48862a07061330 by decide +kernel] at cmp0
    rw [slice_drop _ _ _ 8 (by decide), slice_take _ _ _ 8 (by decide)]
    have cmp1 := slice_compare read (address p 8) 8 ((p256Content.drop 8).take 8) (by decide) (by decide)
    rw [show pack ((p256Content.drop 8).take 8) = 0x48862a080601023d by decide +kernel] at cmp1
    rw [slice_drop _ _ _ 16 (by decide), slice_take _ _ _ 8 (by decide)]
    have cmp2 := slice_compare read (address p 16) 8 ((p256Content.drop 16).take 8) (by decide) (by decide)
    rw [show pack ((p256Content.drop 16).take 8) = 0x0042030701033dce by decide +kernel] at cmp2
    rw [slice_drop _ _ _ 24 (by decide), slice_take _ _ _ 1 (by decide)]
    have cmp3 := slice_compare read (address p 24) 1 (p256Content.drop 24) (by decide) (by decide)
    rw [show pack (p256Content.drop 24) = 4 by decide +kernel] at cmp3
    simp only [ne_eq, cmp0, cmp1, cmp2, cmp3]
  rw [if_neg h89, if_neg h89]
  by_cases h42 : n = 42
  · subst n
    simp only [if_true, if_false]
    rw [slice_take _ _ _ 8 (by decide)]
    have cmp0 := slice_compare read p 8 (edContent.take 8) (by decide) (by decide)
    rw [show pack (edContent.take 8) = 0x0370652b03060530 by decide +kernel] at cmp0
    rw [slice_drop _ _ _ 8 (by decide), slice_take _ _ _ 2 (by decide)]
    have cmp1 := slice_compare read (address p 8) 2 (edContent.drop 8) (by decide) (by decide)
    rw [show pack (edContent.drop 8) = 33 by decide +kernel] at cmp1
    simp only [ne_eq, cmp0, cmp1]
  rw [if_neg h42, if_neg h42]

end Quic.CertSpki
