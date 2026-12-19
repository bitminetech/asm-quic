import Expected.QuicMayElicitRVRing
import Proofs.QuicMayElicitRVPrefix

noncomputable section
namespace Quic.MayElicit.RVImage

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract
open Quic.RingFree.RISCV64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem admit {load : Load .linuxRV} {a : Args} (e : RingGrants load a) (g : RingMapping a)
    {c : RAMMachine} (frame : Frame a c) (entry : RVCall.Entry a.mapping c)
    (pc : (RVCall.afterCall c RVCall.pc RVCall.target).regs.get? .PC = some RVCall.target)
    (lr : (RVCall.afterCall c RVCall.pc RVCall.target).regs.get? .x1 = some (RVCall.pc + 4))
    (sp : (RVCall.afterCall c RVCall.pc RVCall.target).regs.get? .x2 = some (stack a))
    (conn : (RVCall.afterCall c RVCall.pc RVCall.target).regs.get? .x10 = some a.conn)
    (out : (RVCall.afterCall c RVCall.pc RVCall.target).regs.get? .x11 = some (stack a + 40)) :
    let u := RVCall.afterCall c RVCall.pc RVCall.target
    ∃ ctx, LoadedEntry load ⟨ctx, u⟩ ∧ ctx.p = ringArgs a u ∧ ctx.mapping = a.mapping := by
  let u := RVCall.afterCall c RVCall.pc RVCall.target
  have ram := g.write c frame
  have isa : u.regs.get? .misa = some 0x800000000014112d#64 := by
    simp (disch := decide) only [u, RVCall.afterCall, read_put_other, entry.isa]
  have sup : u.regs.get? .senvcfg = some 0#64 := by
    simp (disch := decide) only [u, RVCall.afterCall, read_put_other, entry.supervisor]
  have mach : u.regs.get? .menvcfg = some 0#64 := by
    simp (disch := decide) only [u, RVCall.afterCall, read_put_other, entry.machine]
  have aligned : ∀ i ∈ offsets, Sail.BitVec.access (RVCall.target + BitVec.ofNat 64 i) 0 = 0#1 := by
    decide +kernel
  let ctx : Context := ⟨ringArgs a u, a.mapping, g.footprint, g.scope, g.platform c frame,
    g.wordPlatform c frame, g.separate, pc, conn, out, lr, stack a, sp, e.stackAligned,
    show Sail.BitVec.access (RVCall.pc + 4) 0 = 0#1 by decide +kernel,
    isa, sup, mach, ram.user, ram.mstatus, ram.translationMode, e.inputAligned,
    e.outputAligned, e.inputExtent, e.outputExtent, e.codeExtent, e.readable, e.executableRing,
    e.outputInput, e.outputCode, aligned, g.codeScope, g.code c frame, g.loadScope,
    g.read c frame, g.unmasked c frame, rfl, rfl, ram⟩
  refine ⟨ctx, ⟨rfl, e.atRing.symm, ?_, ?_, ?_, ?_, ?_, e.textExtent,
    e.terminalPadding, e.protectedText⟩, rfl, rfl⟩
  · change RVCall.target.toNat % 4 = 0
    decide +kernel
  · rw [e.atBranch]; rfl
  · rw [e.atBranch]; exact e.continuationExtent
  · rw [e.atBranch]; exact e.continuationExecutable
  · rw [e.atBranch]; exact e.protectedCall

theorem fetched_ring : RingExpected := by
  intro load a e g
  obtain ⟨c, u, run, entry, jump, pc, lr, sp, conn, out, mem, frame⟩ := fetched_prefix a e.toPrefixEntry
  have actual := (RVCall.fetched_call _ _ entry).1
  have eq := (EStateM.Result.ok.inj (jump.symm.trans actual)).2
  subst u
  let start := RVCall.afterCall c RVCall.pc RVCall.target
  obtain ⟨ctx, loaded, args, mapping⟩ := admit e g frame entry pc lr sp conn out
  let s : State := ⟨ctx, start⟩
  obtain ⟨t, steps⟩ := linux_equal.terminationAndBounds.1 load s loaded
  have ret := linux_equal.callingConvention.2 load s _ t loaded steps
  have result := linux_equal.referenceOutput load s _ t loaded steps
  have ok := linux_equal.referenceStatus load s _ t loaded steps
  have current : registered.word s = ringWord a := by
    change Quic.RingFree.Registered.result (mappedBytes ctx.mapping (ctx.p.input + 0x8a8) 8)
      (mappedBytes ctx.mapping (ctx.p.input + 0x898) 8) = _
    rw [args, mapping]
    rfl
  refine ⟨c, start, ctx, t.machine, run, jump, loaded, args, steps.2.1,
    ?_, ?_, ok, ?_, ?_, ?_⟩
  · rw [← e.atBranch]; exact ret.1
  · exact (ret.2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans sp
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨p, np, x1, x2, x10, x11, x12, x13, x14⟩ := hr
    have stable := ret.2 r p np x10 x12 x13 x14
    change t.machine.regs.get? r = (RVCall.afterCall c RVCall.pc RVCall.target).regs.get? r at stable
    rw [stable, RVCall.afterCall, read_put_other _ _ _ _ p, read_put_other _ _ _ _ x1,
      read_put_other _ _ _ _ np, read_put_other _ _ _ _ np]
    exact frame.1 r p np x2 x11
  · have write := result.1
    change t.machine.mem = (patchWord start ctx.p.physical (registered.word s)).mem at write
    rw [write, args, current]
    exact wordMem (s := start) (t := saved a) _ _ mem
  · intro i hi
    have byte := result.2 i hi
    change t.machine.mem[(ctx.p.physical + BitVec.ofNat 64 i).toNat]? =
      some ((registered.word s >>> (8 * i)).setWidth 8) at byte
    rw [args, current] at byte
    exact byte

end Quic.MayElicit.RVImage
