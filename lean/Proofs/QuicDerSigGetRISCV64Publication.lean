import Proofs.QuicDerSigGetRISCV64Setup

set_option maxRecDepth 1000000
set_option maxHeartbeats 600000

namespace Quic.DerSigGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntGet (Access address address_zero callReturn region slice)
open Quic.DerIntGet.RISCV64 (reg branchTest)

def publicationTrace (p : Public) : List Access :=
  [readAt p.entry 196 (stackSlot p 6) 8, writeAt p.entry 200 p.found 8,
    event p.entry 204] ++ returnTrace p

def rejectTrace (p : Public) : List Access := event p.entry 192 :: publicationTrace p

structure ReturnState (l : Put24.Contract.Load .linuxRV) (g : Invocation) (s : RAMMachine)
    (status : Address) : Prop where
  pc : s.regs.get? .PC = some (callReturn l)
  next : s.regs.get? .nextPC = some (callReturn l)
  code : reg s .x10 = status
  frame : Frame g {g with machine := s}

theorem publish {l g s f link} (a : Stage l g s 196 f link) (h : Loaded l g)
    (sp : f .x2 = frameAddress (key l g)) (args : SavedArgs (key l g) g s)
    (enough : 8 ≤ (key l g).foundCapacity) :
    let p := key l g
    ∃ t, Executes (publicationTrace p) s t ∧ ReturnState l g t 0 ∧
      liveWord g t p.found = f .x5 ∧ ByteFrame g (region p.found 8).Contains s t := by
  let p := key l g
  have cap := h.geometry.declared.2.1
  change p.foundCapacity ≤ g.extents.found at cap
  change 8 ≤ p.foundCapacity at enough
  have fit : 8 ≤ g.extents.found := by omega
  have valid := Quic.DerIntGet.valid_mono fit (h.geometry.valid (region p.found g.extents.found) (by simp [p]))
  obtain ⟨u, rf, a200, memU⟩ := a.loadStack h .x12 6 (by decide) (by decide) rfl sp
  obtain ⟨w, a204, scope, value⟩ := a200.store h 5 .x12 0 p.found (f .x5) (by decide) rfl
    (show savedWord p g s 6 + 0#64 = p.found by rw [BitVec.add_zero, args.found])
    (fun next => (a200.regs.stage next).at .x5) (fun _ fr => h.foundWrite _ fr fit)
    (h.geometry.aligned p.found (by simp [p]))
    (fun i hi => h.physicalWord _ (Or.inl rfl) i hi) valid
    (fun i hi => Or.inl (Quic.DerIntGet.contains_of_index _
      (h.geometry.valid (region p.found g.extents.found) (by simp [p])) (by omega)))
  let v := put (patchWord (put u .nextPC (address l.actualEntry 204)) (g.physicalAt p.found) (f .x5)) .PC (address l.actualEntry 204)
  change Executes _ u v at w
  obtain ⟨z, rc, a208, memZ⟩ := a204.add' h .x10 none 0 0 (by decide) rfl rfl
  have same : savedWord p g v 8 = savedWord p g u 8 := by
    apply wordCongr
    intro i hi
    apply scope
    intro write
    have here := stackSlotByte h (by decide : 8 < 10)
      (Quic.DerIntGet.contains_of_index _ (stackSlotValid h 8 (by decide)) hi)
    exact h.geometry.writableDisjoint.2.1 _ (Quic.DerIntGet.contains_mono fit write) here
  have linkSaved : savedWord p g z 8 = callReturn l :=
    (liveWord_mem memZ).trans (same.trans (args.mem memU).link)
  obtain ⟨t, rret, pc, next, status, memT, frame⟩ := finishReturn a208 h sp linkSaved
  exact ⟨t, rf.append (w.append (rc.append rret)), ⟨pc, next, status, frame⟩,
    (liveWord_mem (memT.trans memZ)).trans value, (scope.memLeft memU.symm).memRight (memT.trans memZ)⟩

theorem reject {l g s f link} (a : Stage l g s 192 f link) (h : Loaded l g)
    (sp : f .x2 = frameAddress (key l g)) (args : SavedArgs (key l g) g s)
    (enough : 8 ≤ (key l g).foundCapacity) :
    let p := key l g
    ∃ t, Executes (rejectTrace p) s t ∧ ReturnState l g t 0 ∧
      liveWord g t p.found = 0 ∧ ByteFrame g (region p.found 8).Contains s t := by
  obtain ⟨u, rz, a196, memU⟩ := a.add' h .x5 none 0 0 (by decide) rfl rfl
  obtain ⟨t, run, returned, value, scope⟩ := publish a196 h sp (args.mem memU) enough
  exact ⟨t, rz.append run, returned, value, scope.memLeft memU.symm⟩

theorem integerPublication {p : Public} {g : Invocation} {m : RAMMachine} {ret : Address} {start slot : Nat}
    (count : p.bytes.length = p.count) (startPos : 0 < start) (startBound : start ≤ p.count)
    (max : p.count ≤ 72) (published : IntegerValue (integerPublic p ret start slot) g m) :
    let next := (savedWord p g m 4).toNat
    next ≤ p.count ∧
    (next = 0 → (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 = some ⟨0, none⟩) ∧
    (0 < next → ∃ scalar,
      (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 = some ⟨next, some scalar⟩ ∧
      slice (liveByte g m) (address p.signature slot) 32 = scalar) := by
  let suffix := (p.bytes.take p.count).drop start
  have suffixLen : suffix.length = p.count - start := by simp [suffix, count]
  change (match (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 with
    | none => True
    | some v => savedWord p g m 4 = BitVec.ofNat 64 v.next ∧
        match v.magnitude with
        | none => True
        | some bytes => slice (liveByte g m) (address p.signature slot) 32 = bytes ∧
          Quic.DerIntGet.CanonicalPrefix suffix bytes (v.next - start)) at published
  cases decoded : Quic.DerIntGet.parse suffix with
  | none =>
    have eq : (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 = some ⟨0, none⟩ := by
      unfold Quic.DerIntGet.reference
      simp only [Nat.lt_irrefl, or_self, if_false, ← show suffix = (p.bytes.take p.count).drop start from rfl, decoded]
    rw [eq] at published
    have zero : (savedWord p g m 4).toNat = 0 := by
      rw [published.1]
      decide
    simp [zero, eq]
  | some result =>
    obtain ⟨used, value⟩ := result
    have eq : (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 =
        some ⟨start + used, some value⟩ := by
      unfold Quic.DerIntGet.reference
      simp only [Nat.lt_irrefl, or_self, if_false, ← show suffix = (p.bytes.take p.count).drop start from rfl, decoded]
    rw [eq] at published
    have usedBound := (Quic.DerIntGet.parse_canonical decoded).2.1
    rw [suffixLen] at usedBound
    have bound : start + used ≤ p.count := by omega
    have small : start + used < 2^64 := by omega
    have next : (savedWord p g m 4).toNat = start + used := by
      rw [published.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    dsimp only
    rw [next]
    refine ⟨bound, ?_, fun _ => ⟨value, eq, published.2.1⟩⟩
    intro impossible
    omega

def endTrace (p : Public) : List Access :=
  [readAt p.entry 164 (stackSlot p 4) 8, readAt p.entry 168 (stackSlot p 0) 8,
    event p.entry 172]

def successTrace (p : Public) : List Access :=
  [event p.entry 176, event p.entry 180] ++ publicationTrace p

theorem compareEnd {l g s f link} (a : Stage l g s 164 f link) (h : Loaded l g)
    (sp : f .x2 = frameAddress (key l g)) (args : SavedArgs (key l g) g s)
    (enough : 8 ≤ (key l g).foundCapacity)
    (count : (savedWord (key l g) g s 0).toNat = (key l g).count) :
    let p := key l g
    let done := (savedWord p g s 4).toNat = p.count
    ∃ t, Executes (endTrace p ++ if done then successTrace p else rejectTrace p) s t ∧
      ReturnState l g t 0 ∧ liveWord g t p.found = (if done then 1 else 0) ∧
      ByteFrame g (region p.found 8).Contains s t := by
  let p := key l g
  let n := savedWord p g s 4
  let c := savedWord p g s 0
  let done := n.toNat = p.count
  obtain ⟨u, rn, a168, memU⟩ := a.loadStack h .x5 4 (by decide) (by decide) rfl sp
  obtain ⟨v, rc, a172, memV⟩ := a168.loadStack h .x6 0 (by decide) (by decide) rfl sp
  have rwc : savedWord p g u 0 = c := liveWord_mem memU
  have route : (if branchTest .BNE n (savedWord p g u 0) then 192 else 176) =
      (if done then 176 else 192) := by
    rw [rwc]
    change c.toNat = p.count at count
    by_cases eq : done
    · have same : n = c := BitVec.eq_of_toNat_eq (eq.trans count.symm)
      simp [branchTest, eq, same]
    · have ne : n ≠ c := fun e => eq ((congrArg BitVec.toNat e).trans count)
      simp [branchTest, eq, ne]
  obtain ⟨w, br, stage, memW⟩ := a172.branch' h (some .x5) (some .x6) _ .endOffset route
  have before := rn.append (rc.append br)
  have same := memW.trans (memV.trans memU)
  change ∃ t, Executes (endTrace p ++ if done then successTrace p else rejectTrace p) s t ∧
      ReturnState l g t 0 ∧ liveWord g t p.found = (if done then 1 else 0) ∧
      ByteFrame g (region p.found 8).Contains s t
  by_cases eq : done
  · simp only [if_pos eq] at stage ⊢
    obtain ⟨x, set, a180, memX⟩ := stage.add' h .x5 none 1 1 (by decide) rfl rfl
    obtain ⟨y, jump, a196, memY⟩ := a180.jump' h (dest := 196) (by decide) (by decide) rfl
      (by change l.actualEntry + 180#64 + 16#64 = l.actualEntry + 196#64; bv_omega)
    have since := memY.trans (memX.trans same)
    obtain ⟨t, tail, ret, found, scope⟩ := publish a196 h sp (args.mem since) enough
    exact ⟨t, before.append ((set.append jump).append tail), ret, found, scope.memLeft since.symm⟩
  · simp only [if_neg eq] at stage ⊢
    obtain ⟨t, tail, ret, found, scope⟩ := reject stage h sp (args.mem same) enough
    exact ⟨t, before.append tail, ret, found, scope.memLeft same.symm⟩

end Quic.DerSigGet.RISCV64
