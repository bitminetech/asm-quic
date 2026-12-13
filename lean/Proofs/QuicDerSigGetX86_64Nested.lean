import Proofs.QuicDerSigGetX86_64Borrow

set_option maxRecDepth 10000

namespace Quic.DerSigGet.X86_64

open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address callReturn region)
open Quic.DerIntGet.X86_64 (ByteFrame)
open Quic.Put24.Contract (Load)

theorem preparedByPush {p : Public} {s : Cpu} {start slot : Nat} (ret dest : Address)
    (setup : Prepared p {s with regs := s.regs.set .rsp (s.regs.rsp - 8)} start slot) :
    Prepared p (jumpCall s ret dest) start slot := by
  let f := s.regs.rsp - 8
  have word (delta : Nat) (low : 8 ≤ delta) (high : delta ≤ 32) :
      (s.mem.writeSize .q f ret).readSize .q (address f delta) =
        s.mem.readSize .q (address f delta) := by
    change (s.mem.writeN f ret 8).readN (address f delta) 8 =
      s.mem.readN (address f delta) 8
    apply Quic.DerIntGet.X86_64.agreeReadN
    intro j hj
    apply Quic.DerIntGet.X86_64.storeOther
    intro i hi
    rw [Quic.DerIntGet.address_add]
    intro equal
    have small : delta+j < 2^64 := by omega
    have tiny : i < 2^64 := by omega
    have equalIndex : BitVec.ofNat 64 (delta+j) = BitVec.ofNat 64 i := by
      change f + BitVec.ofNat 64 (delta+j) = f + BitVec.ofNat 64 i at equal
      bv_omega
    have eq := congrArg BitVec.toNat equalIndex
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt tiny] at eq
    omega
  constructor
  · exact setup.input
  · exact setup.stack
  · exact setup.bounds
  · exact setup.next
  · exact setup.magnitude
  · exact (congrArg BitVec.toNat (word 8 (by decide) (by decide))).trans setup.count
  · exact (congrArg BitVec.toNat (word 16 (by decide) (by decide))).trans setup.offset
  · exact (congrArg BitVec.toNat (word 24 (by decide) (by decide))).trans setup.nextCapacity
  · exact (congrArg BitVec.toNat (word 32 (by decide) (by decide))).trans setup.magnitudeCapacity

theorem runPreparedCall {os : OS} {l inner : Load os.profile} {g : Invocation} {s : Cpu}
    {site start slot : Nat} (h : Loaded os l g) (nested : Nested l inner site)
    (identity : inner.linkedEntry = Quic.DerIntGet.linkedEntry os.profile ∧
      inner.linkedCall ∈ Quic.DerIntGet.linkedCalls os.profile)
    (which : site = 121 ∨ site = 163) (offset : slot = 0 ∨ slot = 32)
    (enough : 64 ≤ (key (os := os) l g.cpu).signatureCapacity)
    (pc : s.rip = address l.actualEntry site) (live : s.ms = none)
    (sp : s.regs.rsp = g.cpu.regs.rsp - 72)
    (frame : ByteFrame (LocalWrites (key (os := os) l g.cpu) g.extents) g.cpu.mem s.mem)
    (setup : Prepared (key (os := os) l g.cpu)
      {s with regs := s.regs.set .rsp (s.regs.rsp - 8)} start slot) :
    let p := key (os := os) l g.cpu
    let entry := jumpCall s (callReturn inner) inner.actualEntry
    let q := integerPublic p (callReturn inner) start slot
    let es := Quic.DerIntGet.X86_64.traceX86 q
    ∃ t, Executes l.actualEntry (integerActual l) [⟨s.rip, none, some (s.regs.rsp - 8, 8)⟩] s entry ∧
      IntegerRun (os := os) l g site es entry t ∧ Executes l.actualEntry (integerActual l) es entry t ∧
      t.rip = callReturn inner ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧
      Quic.DerIntGet.X86_64.Frame entry t ∧
      t.regs.rax.toNat = (Quic.DerIntGet.plannedResult q).1 ∧
      t.mem = Quic.DerIntGet.X86_64.finalMem q entry.mem ∧ IntegerOutput q t.mem ∧
      ByteFrame (Quic.DerIntGet.Published q) entry.mem t.mem ∧
      ByteFrame (LocalWrites p g.extents) g.cpu.mem entry.mem := by
  let p := key (os := os) l g.cpu
  let entry := jumpCall s (callReturn inner) inner.actualEntry
  have setup := preparedByPush (callReturn inner) inner.actualEntry setup
  have actual : entry.regs.rsp = s.regs.rsp - 8 := rfl
  have executed := callStep h nested which (wrapperImageOfFrame h frame) pc live sp
  have stackSize : os.profile.stack = 8 := by cases os <;> rfl
  have whole : (p.stack os.profile).Valid := h.geometry.valid _ (by simp [p])
  have stackValid : p.stackWritable.Valid := by
    apply Quic.DerIntGet.valid_mono (m := 80 + os.profile.stack) (by omega)
    exact whole
  have push : ByteFrame (LocalWrites p g.extents) s.mem entry.mem := by
    apply ByteFrame.word
    intro j hj
    change LocalWrites p g.extents (address (s.regs.rsp - 8) j)
    apply Or.inl
    rw [← actual, setup.stack]
    exact Quic.DerIntGet.contains_of_index _ stackValid (show j < 80 by omega)
  have word : entry.mem.readSize .q entry.regs.rsp = callReturn inner :=
    Quic.DerIntGet.X86_64.readWordWrite _ _ _
  have loaded := loadPreparedInteger h nested identity which offset enough setup rfl word live
    (frame.trans push)
  have run := invokeInteger h nested loaded
  rw [preparedKey h nested setup (frame.trans push)] at run
  obtain ⟨t, innerRun, execution, returned, active, stack, abi, status, mem, out, writes⟩ := run
  rw [actual] at stack
  have restored : t.regs.rsp = s.regs.rsp := by rw [stack]; bv_omega
  exact ⟨t, executed.1, innerRun, execution, returned, active, restored, abi, status, mem, out, writes, frame.trans push⟩

end Quic.DerSigGet.X86_64
