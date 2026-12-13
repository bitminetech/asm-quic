import Proofs.QuicRecvPNX86Frame

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 10000
set_option maxHeartbeats 7000000

theorem readN_eq {m m' : Mem} (base : Address) (n : Nat)
    (same : ∀ j < n, m.read (addr base j) = m'.read (addr base j)) :
    m.readN base n = m'.readN base n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    have tail : m.readN (base+1) n = m'.readN (base+1) n := by
      apply ih
      intro j hj
      rw [show base+1 = addr base 1 from rfl, address_add]
      exact same _ (by omega)
    have head : m.read base = m'.read base := by simpa [addr] using same 0 (by omega)
    simp only [Mem.readN, tail, head]

theorem frameRead {s : Cpu} {m : Mem} (same : FrameOnly s m) (p : Address)
    (apart : ∀ i < 8, ¬ (⟨frame s, 96⟩ : Region).Contains (addr p i)) :
    m.readSize .q p = s.mem.readSize .q p :=
  readN_eq p 8 fun i hi => same _ (apart i hi)

theorem frameDataApart {os : OS} {l : Load os.profile} {g : Guest} (_loaded : Loaded os l g)
    {r : Region} (valid : r.Valid) (apart : r.Disjoint (stackRegion os.profile g.machine.regs.rsp))
    {p : Address} (fit : Fits r p 8) :
    ∀ i < 8, ¬ (⟨frame g.machine, 96⟩ : Region).Contains (addr p i) := by
  intro i hi onStack
  have pValid : (⟨p,8⟩ : Region).Valid := Nat.le_trans fit.2 valid
  have within := regionAt pValid hi
  apply apart _ ⟨Nat.le_trans fit.1 within.1, Nat.lt_of_lt_of_le within.2 fit.2⟩
  change (stackRegion os.profile g.machine.regs.rsp).Contains (addr p i)
  unfold stackRegion
  rw [frameBytes]
  exact ⟨onStack.1, Nat.lt_of_lt_of_le onStack.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩

theorem packetApart {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    ∀ i < 8, ¬ (⟨frame g.machine, 96⟩ : Region).Contains (addr g.layout.packet.base i) := by
  apply frameDataApart loaded (r := g.layout.packet) (loaded.geom.valid _ (by simp))
  · exact (List.pairwise_cons.mp (List.pairwise_cons.mp loaded.geom.separate).2).1 _ (by simp)
  · exact ⟨Nat.le_refl _, Nat.add_le_add_left loaded.geom.extent.2.1 _⟩

theorem countApart {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    ∀ i < 8, ¬ (⟨frame g.machine, 96⟩ : Region).Contains (addr (g.layout.space.base + 72) i) := by
  have valid := loaded.geom.valid g.layout.space (by simp)
  apply frameDataApart loaded valid ((List.pairwise_cons.mp loaded.geom.separate).1 _ (by simp))
  have limit : g.layout.space.base.toNat + g.layout.space.size ≤ 2^64 := valid
  have enough := loaded.geom.extent.1
  change 496 ≤ g.layout.space.size at enough
  change g.layout.space.base.toNat ≤ (addr g.layout.space.base 72).toNat ∧
    (addr g.layout.space.base 72).toNat + 8 ≤ g.layout.space.base.toNat + g.layout.space.size
  rw [addrValue _ _ (by omega)]
  omega

def machinePacket (g : Guest) : Word := g.machine.mem.readSize .q g.layout.packet.base
def machineCount (g : Guest) : Word := g.machine.mem.readSize .q (g.layout.space.base + 72)
def localPointers (g : Guest) : Mem :=
  let m := spillMemory g.machine 6
  let f := addr (frame g.machine) 8
  (m.writeSize .q (addr f 32) g.layout.seen.base).writeSize .q f (g.layout.space.base + 80)

theorem localPointersFrame {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    FrameOnly g.machine (localPointers g) := by
  unfold localPointers
  dsimp only
  rw [address_add]
  exact frameStore loaded
    (frameStore loaded (spillFrame loaded 6 (by decide)) (frameWordAddress loaded 40 (by decide)))
    (frameWordAddress loaded 8 (by decide))

def entryEvents (base : Address) (g : Guest) : List Access :=
  let sp := addr (frame g.machine) 8
  pushEvents base g.machine 6 ++
    [instruction base 10 4, instruction base 14 3,
      readWordEvent base 17 3 g.layout.packet.base, writeWordEvent base 20 5 (addr sp 32),
      instruction base 25 5, writeWordEvent base 30 4 sp,
      readWordEvent base 34 5 (addr g.layout.space.base 72), instruction base 39 4]

theorem entryPrepared {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    ∃ es s, Fragment l g.machine es [] s ∧ es.length = 14 ∧
      s.rip = addr l.actualEntry 43 ∧ s.ms = none ∧ s.regs.rsp = addr (frame g.machine) 8 ∧
      s.regs.r12 = g.layout.space.base ∧ s.regs.r13 = machinePacket g ∧ s.regs.rax = machineCount g ∧
      s.flags = Flags.sub .q (machineCount g) 12
        (Flags.sub .q (g.machine.regs.rsp - 48) 40 g.machine.flags) ∧
      s.mem = localPointers g ∧ es = entryEvents l.actualEntry g := by
  obtain ⟨before, ran, size, pushTrace⟩ := pushed loaded 6 (by decide)
  let q0 := afterPush l g.machine 6
  let q1 := {q0 with
    regs := {q0.regs with rsp := q0.regs.rsp - 40}
    rip := addr q0.rip 4
    flags := Flags.sub .q q0.regs.rsp 40 q0.flags}
  let q2 := move q1 .r12 q1.regs.rdi 3
  let q3 := move q2 .r13 (q2.mem.readSize .q q2.regs.rsi) 3
  let q4 := storeWord q3 (q3.regs.rsp + 32) q3.regs.rdx 5
  let q5 := move q4 .rax (q4.regs.r12 + 80) 5
  let q6 := storeWord q5 q5.regs.rsp q5.regs.rax 4
  let q7 := move q6 .rax (q6.mem.readSize .q (q6.regs.r12 + 72)) 5
  let q8 := statusAt q7 (Flags.sub .q q7.regs.rax 12 q7.flags) 4
  have rsp : q1.regs.rsp = addr (frame g.machine) 8 := by
    change (g.machine.regs.rsp - 48#64) - 40#64 = _
    unfold frame addr
    bv_omega
  have space : q2.regs.r12 = g.layout.space.base := loaded.stateArg
  have packet : q3.regs.r13 = machinePacket g := by
    change (spillMemory g.machine 6).readSize .q g.machine.regs.rsi = _
    rw [loaded.pnArg]
    exact frameRead (spillFrame loaded 6 (by decide)) _ (packetApart loaded)
  have seen : q3.regs.rdx = g.layout.seen.base := loaded.seenArg
  have mem4 : FrameOnly g.machine q4.mem := by
    change FrameOnly g.machine ((spillMemory g.machine 6).writeSize .q (q3.regs.rsp + 32) q3.regs.rdx)
    change q1.regs.rsp = _ at rsp
    change FrameOnly g.machine ((spillMemory g.machine 6).writeSize .q (addr q1.regs.rsp 32) q3.regs.rdx)
    rw [rsp, address_add]
    exact frameStore loaded (spillFrame loaded 6 (by decide)) (frameWordAddress loaded 40 (by decide))
  have mem6 : q6.mem = localPointers g := by
    change ( (spillMemory g.machine 6).writeSize .q (addr q1.regs.rsp 32) q3.regs.rdx).writeSize .q
      q1.regs.rsp (q2.regs.r12 + 80) = _
    rw [rsp, space, seen]
    rfl
  have count : q7.regs.rax = machineCount g := by
    change q6.mem.readSize .q (q2.regs.r12 + 72) = _
    rw [mem6, space]
    exact frameRead (localPointersFrame loaded) _ (countApart loaded)
  have pc0 : q0.rip = addr l.actualEntry 10 := by
    rfl
  have step0 : Fragment l q0 [observe (row ⟨6, by decide⟩) q0] [] q1 := by
    have effect : step (row ⟨6, by decide⟩) q0 = q1 := by
      have h := subtractStack q0 4 loaded.running
      exact h
    exact one loaded ⟨6, by decide⟩ (frameImage loaded (spillFrame loaded 6 (by decide))) loaded.running pc0 effect
  have pc1 : q1.rip = addr l.actualEntry 14 := by
    change addr q0.rip 4 = _; rw [pc0, address_add]
  have step1 : Fragment l q1 [observe (row ⟨7, by decide⟩) q1] [] q2 := by
    have effect : step (row ⟨7, by decide⟩) q1 = q2 := by
      have h := moveReg q1 .r12 .rdi 3 loaded.running
      exact h
    exact one loaded ⟨7, by decide⟩ (frameImage loaded (spillFrame loaded 6 (by decide))) loaded.running pc1 effect
  have pc2 : q2.rip = addr l.actualEntry 17 := by
    change addr q1.rip 3 = _; rw [pc1, address_add]
  have step2 : Fragment l q2 [observe (row ⟨8, by decide⟩) q2] [] q3 := by
    have effect : step (row ⟨8, by decide⟩) q2 = q3 := by
      have h := loadWord q2 .r13 .rsi 0 3 loaded.running
      rw [show q2.regs.get .rsi = q2.regs.rsi from rfl, show (0 : Word) = 0#64 from rfl, BitVec.add_zero] at h
      exact h
    exact one loaded ⟨8, by decide⟩ (frameImage loaded (spillFrame loaded 6 (by decide))) loaded.running pc2 effect
  have pc3 : q3.rip = addr l.actualEntry 20 := by
    change addr q2.rip 3 = _; rw [pc2, address_add]
  have step3 : Fragment l q3 [observe (row ⟨9, by decide⟩) q3] [] q4 := by
    have effect : step (row ⟨9, by decide⟩) q3 = q4 := by
      have h := storeReg q3 .rsp .rdx 32 5 loaded.running
      exact h
    exact one loaded ⟨9, by decide⟩ (frameImage loaded (spillFrame loaded 6 (by decide))) loaded.running pc3 effect
  have pc4 : q4.rip = addr l.actualEntry 25 := by
    change addr q3.rip 5 = _; rw [pc3, address_add]
  have step4 : Fragment l q4 [observe (row ⟨10, by decide⟩) q4] [] q5 := by
    have effect : step (row ⟨10, by decide⟩) q4 = q5 := by
      have h := leaWord q4 .rax .r12 80 5 loaded.running
      exact h
    exact one loaded ⟨10, by decide⟩ (frameImage loaded (mem4)) loaded.running pc4 effect
  have pc5 : q5.rip = addr l.actualEntry 30 := by
    change addr q4.rip 5 = _; rw [pc4, address_add]
  have step5 : Fragment l q5 [observe (row ⟨11, by decide⟩) q5] [] q6 := by
    have effect : step (row ⟨11, by decide⟩) q5 = q6 := by
      have h := storeReg q5 .rsp .rax 0 4 loaded.running
      rw [show q5.regs.get .rsp = q5.regs.rsp from rfl, show (0 : Word) = 0#64 from rfl, BitVec.add_zero] at h
      exact h
    exact one loaded ⟨11, by decide⟩ (frameImage loaded (mem4)) loaded.running pc5 effect
  have pc6 : q6.rip = addr l.actualEntry 34 := by
    change addr q5.rip 4 = _; rw [pc5, address_add]
  have step6 : Fragment l q6 [observe (row ⟨12, by decide⟩) q6] [] q7 := by
    have effect : step (row ⟨12, by decide⟩) q6 = q7 := by
      have h := loadWord q6 .rax .r12 72 5 loaded.running
      exact h
    exact one loaded ⟨12, by decide⟩ (frameImage loaded (mem6.symm ▸ localPointersFrame loaded)) loaded.running pc6 effect
  have pc7 : q7.rip = addr l.actualEntry 39 := by
    change addr q6.rip 5 = _; rw [pc6, address_add]
  have step7 : Fragment l q7 [observe (row ⟨13, by decide⟩) q7] [] q8 := by
    have effect : step (row ⟨13, by decide⟩) q7 = q8 := by
      have h := cmpImm q7 .rax 12 4 loaded.running
      exact h
    exact one loaded ⟨13, by decide⟩ (frameImage loaded (mem6.symm ▸ localPointersFrame loaded)) loaded.running pc7 effect
  let all := (((((((ran.append step0).append step1).append step2).append step3).append step4).append step5).append step6).append step7
  refine ⟨_, q8, all, by simp [size], ?_, loaded.running, rsp, space, packet, count, ?_, mem6, ?_⟩
  · change addr q7.rip 4 = _
    rw [pc7, address_add]
  · change Flags.sub .q q7.regs.rax 12 _ = _
    rw [count]
    rfl
  · have arg : q2.regs.rsi = g.layout.packet.base := loaded.pnArg
    have sp3 : q3.regs.rsp = addr (frame g.machine) 8 := rsp
    have sp5 : q5.regs.rsp = addr (frame g.machine) 8 := rsp
    have base6 : q6.regs.r12 = g.layout.space.base := space
    unfold entryEvents
    rw [pushTrace]
    observe_word
    rw [pc0, pc1, pc2, pc3, pc4, pc5, pc6, pc7, arg, sp3, sp5, base6]
    simp [addr, List.append_assoc]

end Quic.RecvPN.X86_64
