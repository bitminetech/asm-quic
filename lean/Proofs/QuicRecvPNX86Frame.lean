import Proofs.QuicRecvPNX86TraceEvent

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

def frame (s : Cpu) : Address := s.regs.rsp - 96

theorem frameLocal (os : OS) (s : Cpu) : localStack os.profile s.regs.rsp = ⟨frame s, 96⟩ := by
  simp [localStack, stackRegion, frame, frameBytes]

theorem frameNatural {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    (frame g.machine).toNat = g.machine.regs.rsp.toNat - 96 := by
  have bound := loaded.geom.stackBase
  rw [frameBytes] at bound
  unfold frame
  exact BitVec.toNat_sub_of_le bound

theorem frameValid {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    (⟨frame g.machine, 96⟩ : Region).Valid := by
  have known := loaded.geom.valid (stackRegion os.profile g.machine.regs.rsp) (by simp)
  unfold stackRegion at known
  rw [frameBytes] at known
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) known

theorem frameDisjoint {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    ∀ r ∈ codeRegions l, r.Disjoint (⟨frame g.machine, 96⟩ : Region) := by
  intro r member a code stack
  have split := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
    (List.pairwise_cons.mp loaded.geom.separate).2).2).2
  have apart := split.1 r (by simp [member])
  apply apart a _ code
  change (stackRegion os.profile g.machine.regs.rsp).Contains a
  unfold stackRegion
  rw [frameBytes]
  exact ⟨stack.1, Nat.lt_of_lt_of_le stack.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩

def FrameOnly (s : Cpu) (m : Mem) : Prop :=
  ∀ a, ¬ (⟨frame s, 96⟩ : Region).Contains a → m.read a = s.mem.read a

theorem frameStore {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {m : Mem} (prior : FrameOnly g.machine m) {p v : Word} (fit : Fits ⟨frame g.machine, 96⟩ p 8) :
    FrameOnly g.machine (m.writeSize .q p v) := by
  intro a outside
  change (m.writeN p v 8).read a = _
  rw [writeNOutside, prior _ outside]
  intro i hi same
  have valid : (⟨p, 8⟩ : Region).Valid := Nat.le_trans fit.2 (frameValid loaded)
  have inside := regionAt valid hi
  exact outside (same.symm ▸ ⟨Nat.le_trans fit.1 inside.1, Nat.lt_of_lt_of_le inside.2 fit.2⟩)

theorem frameImage {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {m : Mem} (outside : FrameOnly g.machine m) :
    HasImage m l.actualEntry Linked.recvX86.bytes := by
  intro i hi
  have present := loaded.recvText
  rw [profile_is_x86] at present
  rw [outside _ (fun onStack => frameDisjoint loaded _ (by simp [codeRegions, profile_is_x86]) _
    (receiverContains loaded hi) onStack)]
  exact present i hi

theorem frameWordAddress {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (i : Nat) (bounds : i + 8 ≤ 96) : Fits ⟨frame g.machine, 96⟩ (addr (frame g.machine) i) 8 := by
  have lim : (frame g.machine).toNat + 96 ≤ 2^64 := frameValid loaded
  change (frame g.machine).toNat ≤ (addr (frame g.machine) i).toNat ∧
    (addr (frame g.machine) i).toNat + 8 ≤ (frame g.machine).toNat + 96
  rw [addrValue _ _ (by omega)]
  omega

def savedReg : Nat → GPR
  | 0 => .rbx
  | 1 => .rbp
  | 2 => .r12
  | 3 => .r13
  | 4 => .r14
  | _ => .r15

def spill (s : Cpu) (n : Nat) : Address := s.regs.rsp - BitVec.ofNat 64 (8*n)

def spillMemory (s : Cpu) : Nat → Mem
  | 0 => s.mem
  | n+1 => (spillMemory s n).writeSize .q (spill s (n+1)) (s.regs.get (savedReg n))

def afterPush {os : OS} (l : Load os.profile) (s : Cpu) (n : Nat) : Cpu :=
  {s with
    regs := {s.regs with rsp := spill s n}
    mem := spillMemory s n
    rip := addr l.actualEntry receiverEncodings[n]!.1}

theorem spillLocation (s : Cpu) {n : Nat} (limit : n ≤ 12) :
    spill s n = addr (frame s) (96 - 8*n) := by
  unfold spill frame addr
  have h : (BitVec.ofNat 64 (96 - 8*n)) + BitVec.ofNat 64 (8*n) = 96 := by
    rw [← BitVec.ofNat_add, show 96 - 8*n + 8*n = 96 by omega]
    rfl
  bv_omega

theorem spillFrame {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (n : Nat) (bound : n ≤ 6) : FrameOnly g.machine (spillMemory g.machine n) := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    change FrameOnly g.machine ((spillMemory g.machine n).writeSize .q
      (spill g.machine (n+1)) (g.machine.regs.get (savedReg n)))
    apply frameStore loaded (ih (by omega))
    rw [spillLocation _ (by omega)]
    exact frameWordAddress loaded _ (by omega)

private theorem pushRow (i : Nat) (inside : i < 6) :
    receiverEncodings[i]!.2.2 = ⟨.push .q (.reg (savedReg i)), if i < 2 then 1 else 2⟩ ∧
      receiverEncodings[i]!.1 + (if i < 2 then 1 else 2) = receiverEncodings[i+1]!.1 := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def pushEvents (entry : Address) (s : Cpu) : Nat → List Access
  | 0 => []
  | n+1 => pushEvents entry s n ++
    [writeWordEvent entry receiverEncodings[n]!.1 (if n < 2 then 1 else 2) (spill s (n+1))]

theorem pushStep {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (n : Nat) (within : n < 6) :
    ∃ es, Fragment l (afterPush l g.machine n) es [] (afterPush l g.machine (n+1)) ∧ es.length = 1 ∧ es =
      [writeWordEvent l.actualEntry receiverEncodings[n]!.1 (if n < 2 then 1 else 2)
        (spill g.machine (n+1))] := by
  have tableSize : 6 ≤ receiverEncodings.length := by decide
  let i : Fin receiverEncodings.length := ⟨n, by omega⟩
  let s := afterPush l g.machine n
  have enc : row i = receiverEncodings[n]!.2.2 := by
    simp [row, i, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
  obtain ⟨op, offset⟩ := pushRow n within
  have live : s.ms = none := loaded.running
  have read : s.regs.get (savedReg n) = g.machine.regs.get (savedReg n) := by
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases cases with h | h | h | h | h | h <;> simp [s, h, afterPush, savedReg, Regs.get]
  have nextSP : s.regs.rsp - (8 : Word) = spill g.machine (n+1) := by
    change spill g.machine n - 8#64 = _
    unfold spill
    rw [show 8*(n+1) = 8*n+8 by omega, BitVec.ofNat_add, BitVec.sub_sub]
  have stepEq : step (row i) s = afterPush l g.machine (n+1) := by
    rw [enc, op, pushReg _ _ _ live, read, nextSP]
    change {s with
      regs := {s.regs with rsp := spill g.machine (n+1)}
      mem := spillMemory g.machine (n+1)
      rip := addr (addr l.actualEntry receiverEncodings[n]!.1) (if n < 2 then 1 else 2)} = _
    rw [address_add, offset]
    rfl
  have count : callsAt l (row i) s (afterPush l g.machine (n+1)) = [] := by rw [enc, op]; rfl
  have fetched := one loaded i (frameImage loaded (spillFrame loaded n (by omega))) live
    (show s.rip = _ by rw [show s.rip = addr l.actualEntry receiverEncodings[n]!.1 from rfl]; congr 2; simp [i, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]) stepEq
  rw [count] at fetched
  refine ⟨_, fetched, rfl, ?_⟩
  rw [enc, op]
  change [(⟨s.rip, s.rip, (if n < 2 then 1 else 2), none, some (s.regs.rsp - (8 : Word),8)⟩ : Access)] = _
  rw [nextSP]
  rfl

theorem pushed {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (n : Nat) (within : n ≤ 6) :
    ∃ es, Fragment l g.machine es [] (afterPush l g.machine n) ∧ es.length = n ∧
      es = pushEvents l.actualEntry g.machine n := by
  induction n with
  | zero =>
    have initial : afterPush l g.machine 0 = g.machine := by
      unfold afterPush spill spillMemory
      have pc : addr l.actualEntry receiverEncodings[0]!.1 = g.machine.rip := by
        change l.actualEntry + 0#64 = _
        rw [BitVec.add_zero, loaded.start]
      simp only [Nat.mul_zero, BitVec.sub_zero, pc]
    rw [initial]
    exact ⟨[], .done _, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a, h, na, prev⟩ := ih (by omega)
    obtain ⟨b, k, nb, next⟩ := pushStep loaded n (by omega)
    exact ⟨_, h.append k, by simp [na, nb], by rw [prev, next]; rfl⟩

end Quic.RecvPN.X86_64
