import Proofs.QuicDerSigGetRISCV64Formula

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Quic.DerSigGet.RISCV64
open LeanRV64D
open Quic.RISCV64.LinuxRAM
open Quic.DerIntGet (Access address address_zero callReturn region)
open Quic.DerIntGet.RISCV64 (Assignment Resolved traceRV)

def firstCallTrace (p : Public) : List Access :=
  headerTrace p ++ firstSetupTrace p ++ [event p.entry 124]

def firstIntegerTrace (p : Public) : List Access :=
  traceRV (integerPublic p (address p.entry 128) 2 0)

def secondCallTrace (p : Public) : List Access :=
  nextTrace p ++ secondSetupTrace p ++ [event p.entry 160]

def secondIntegerTrace (p : Public) (start : Nat) : List Access :=
  traceRV (integerPublic p (address p.entry 164) start 32)

structure PreservedArgs (p : Public) (g : Invocation) (s : RAMMachine) : Prop where
  saved : SavedArgs p g s
  count : (savedWord p g s 0).toNat = p.count
  nextCap : (savedWord p g s 2).toNat = 8
  magCap : (savedWord p g s 3).toNat = 32

theorem preservedArgs {l g s t ret start slot} (h : Loaded l g)
    (which : slot = 0 ∨ slot = 32) (enough : 64 ≤ (key l g).signatureCapacity)
    (scope : ByteFrame g (Quic.DerIntGet.Published (integerPublic (key l g) ret start slot)) s t)
    (ready : Prepared (key l g) g s start slot) (args : SavedArgs (key l g) g s) :
    PreservedArgs (key l g) g t := by
  have keep := keepStackAfterInteger h which enough scope
  refine ⟨args.keep (fun k lo hi => keep k (by omega) (by omega)), ?_, ?_, ?_⟩
  · rw [keep 0 (by decide) (by decide)]
    simpa only [savedWord, stackSlot, Nat.mul_zero, address_zero] using ready.count
  · exact (congrArg BitVec.toNat (keep 2 (by decide) (by decide))).trans ready.nextCapacity
  · exact (congrArg BitVec.toNat (keep 3 (by decide) (by decide))).trans ready.magnitudeCapacity

theorem executeFirst {l g} (h : Loaded l g) (registered : RegisteredInteger)
    (sized : ¬ short (key l g)) (valid : ¬ (badCount (key l g) ∨ ¬ sequencePassed (key l g)))
    (enough : 64 ≤ (key l g).signatureCapacity)
    (bounded : (key l g).count ≤ 72) :
    let p := key l g
    let q := integerPublic p (address p.entry 128) 2 0
    ∃ u pre t f, Executes (firstCallTrace p) g.machine u ∧
      IntegerRun l g 124 (firstIntegerTrace p) u t ∧ Executes (firstIntegerTrace p) u t ∧
      Stage l g t 128 f (address p.entry 128) ∧ f .x2 = frameAddress p ∧
      IntegerValue q g t ∧ ByteFrame g (Quic.DerIntGet.Published q) pre t ∧
      ByteFrame g p.stackWritable.Contains g.machine pre ∧ PreservedArgs p g t := by
  let p := key l g
  obtain ⟨m, _, header, a88, regs, args, frame⟩ := executeHeader h sized
  rw [if_neg valid] at a88
  obtain ⟨pre, _, setup, a124, prep, saved, stack⟩ := firstSetup a88 h regs args bounded
  obtain ⟨u, t, f, jump, inner, run, pc, sp, link, active, resolved, value, writes⟩ :=
    mappedInteger h registered (Or.inl rfl) enough a124.frame prep a124.regs a124.pc
  let q := integerPublic p (address p.entry 128) 2 0
  change ∀ a, ¬ Quic.DerIntGet.Published q a → _ at writes
  have scope : ByteFrame g (Quic.DerIntGet.Published q) pre t := fun a outside => writes a outside
  have frameReg : f .x2 = frameAddress p := Option.some.inj ((resolved .x2).symm.trans sp)
  exact ⟨u, pre, t, f, (header.append setup).append jump, inner, run, ⟨pc, resolved, active, link⟩,
    frameReg, value, scope, frame.trans stack, preservedArgs h (Or.inl rfl) enough scope prep saved⟩

theorem executeSecond {l g first f} (h : Loaded l g) (registered : RegisteredInteger)
    (enough : 64 ≤ (key l g).signatureCapacity)
    (a128 : Stage l g first 128 f (address (key l g).entry 128))
    (sp : f .x2 = frameAddress (key l g)) (args : PreservedArgs (key l g) g first)
    (nonzero : (savedWord (key l g) g first 4).toNat ≠ 0) :
    let p := key l g
    let start := (savedWord p g first 4).toNat
    let q := integerPublic p (address p.entry 164) start 32
    ∃ u pre t f', Executes (secondCallTrace p) first u ∧
      IntegerRun l g 160 (secondIntegerTrace p start) u t ∧ Executes (secondIntegerTrace p start) u t ∧
      Stage l g t 164 f' (address p.entry 164) ∧ f' .x2 = frameAddress p ∧
      IntegerValue q g t ∧ ByteFrame g (Quic.DerIntGet.Published q) pre t ∧
      ByteFrame g p.stackWritable.Contains first pre ∧ PreservedArgs p g t := by
  let p := key l g
  let n := savedWord p g first 4
  have nz : n ≠ 0 := fun eq => nonzero (congrArg BitVec.toNat eq)
  obtain ⟨m, gate, a136, memM⟩ := firstNext a128 h sp
  change Stage l g m (if n = 0 then 192 else 136) (f.set .x5 n) _ at a136
  rw [if_neg nz] at a136
  obtain ⟨pre, _, setup, a160, prep, saved, stack⟩ := secondSetup a136 h sp (args.saved.mem memM)
    ((congrArg BitVec.toNat (liveWord_mem memM)).trans args.count)
    ((congrArg BitVec.toNat (liveWord_mem memM)).trans args.nextCap)
    ((congrArg BitVec.toNat (liveWord_mem memM)).trans args.magCap)
  let q := integerPublic p (address p.entry 164) n.toNat 32
  have prep' : Prepared p g pre n.toNat 32 := prep
  obtain ⟨u, t, f', jump, inner, run, pc, sp', link, active, resolved, value, writes⟩ :=
    mappedInteger h registered (Or.inr rfl) enough a160.frame prep' a160.regs a160.pc
  change ∀ a, ¬ Quic.DerIntGet.Published q a → _ at writes
  have scope : ByteFrame g (Quic.DerIntGet.Published q) pre t := fun a outside => writes a outside
  have frameReg : f' .x2 = frameAddress p := Option.some.inj ((resolved .x2).symm.trans sp')
  exact ⟨u, pre, t, f', (gate.append setup).append jump, inner, run, ⟨pc, resolved, active, link⟩,
    frameReg, value, scope, stack.memLeft memM.symm, preservedArgs h (Or.inr rfl) enough scope prep' saved⟩

end Quic.DerSigGet.RISCV64
