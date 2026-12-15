import Proofs.QuicLayoutRVValidate

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

attribute [local irreducible] readWord byteAt word

private theorem regAdd {c : Context} {s : RAMMachine} {row : InstructionSite}
    (src rhs dst : Arg) (v w : Address) (a : src.read s = some v) (b : rhs.read s = some w)
    (instruction : expand row.instruction = .RTYPE (rhs.index, src.index, dst.index, .ADD)) :
    (executeSite row.instruction).run (staged c s (row.offset + row.encoding.width)) =
      .ok (.Retire_Success ()) (dst.write (staged c s (row.offset + row.encoding.width))
        (v + w)) := by
  rw [executeSite, instruction]
  exact addReg _ src rhs dst v w ((readArg_atNext _ _ _).trans a) ((readArg_atNext _ _ _).trans b)

private theorem regMul {c : Context} {s : RAMMachine} {row : InstructionSite}
    (src rhs dst : Arg) (v w : Address) (a : src.read s = some v) (b : rhs.read s = some w)
    (instruction : expand row.instruction = .MUL (rhs.index, src.index, dst.index, mulLow)) :
    (executeSite row.instruction).run (staged c s (row.offset + row.encoding.width)) =
      .ok (.Retire_Success ()) (dst.write (staged c s (row.offset + row.encoding.width))
        (v * w)) := by
  rw [executeSite, instruction]
  exact mulReg _ src rhs dst v w ((readArg_atNext _ _ _).trans a) ((readArg_atNext _ _ _).trans b)

private theorem maskHeap {c : Context} {s : RAMMachine} {row : InstructionSite}
    (v : Address) (a : Arg.a2.read s = some v)
    (instruction : expand row.instruction = .ITYPE (-64, r 12, r 12, .ANDI)) :
    (executeSite row.instruction).run (staged c s (row.offset + row.encoding.width)) =
      .ok (.Retire_Success ()) (Arg.a2.write (staged c s (row.offset + row.encoding.width))
        (v &&& 0xffffffffffffffc0#64)) := by
  rw [executeSite, instruction]
  exact andi _ (-64) .a2 .a2 v ((readArg_atNext _ _ _).trans a)

def arithmeticSites : List SiteIndex := [64,65,66,67,68,69,70,71,72,73,74,75]

def computed (c : Context) (s : RAMMachine) : Prop :=
  let r := calculate (cfg c)
  Arg.a3.read s = some c.outputPtr ∧
  Arg.a0.read s = some (BitVec.ofNat 64 r.stateSize) ∧
  Arg.a1.read s = some (BitVec.ofNat 64 r.streamOffset) ∧
  Arg.a2.read s = some (BitVec.ofNat 64 r.heapOffset)

theorem compute {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (s : RAMMachine) (start : AtSite entry.context s 228) (regs : live64 entry.context s)
    (validCfg : valid (cfg entry.context)) :
    ∃ t, BeforeReturn s (arithmeticSites.map (plain entry.context)) t ∧
      AtSite entry.context t 268 ∧ t.mem = s.mem ∧ computed entry.context t := by
  let c := entry.context
  let x := word (cfg c).connections
  let y := word (cfg c).streams
  let z := word (cfg c).heapBytes
  let stream := x * 2520 + 1480
  let heap := (y * 352 + stream + 63) &&& 0xffffffffffffffc0#64
  obtain ⟨_,out,rx,ry,rz⟩ := regs
  have hx : x.toNat = (cfg c).connections := sized (cfgBound c 56)
  have hy : y.toNat = (cfg c).streams := sized (cfgBound c 64)
  have hz : z.toNat = (cfg c).heapBytes := sized (cfgBound c 72)
  obtain ⟨st,hp,sz⟩ := calculation_exact (cfg c) validCfg x y z hx hy hz
  have streamEq : stream = streamWord x := BitVec.add_comm _ _
  have heapEq : heap = heapWord x y := by
    unfold heap heapWord
    rw [streamEq, BitVec.add_comm (y * 352)]
  let s64 := writeAt c s 230 .a3 (0 + c.outputPtr)
  have at64 := writeAtSite start 230 .a3 (0 + c.outputPtr)
  have step64 : BeforeReturn s [plain c 64] s64 :=
    retireSilent h (site 64) (siteListed 64) start rfl rfl .a3 (0 + c.outputPtr)
      (regAdd .zero .a2 .a3 0 c.outputPtr rfl out rfl)
  let s65 := writeAt c s64 232 .a7 4096
  have at65 := writeAtSite at64 232 .a7 4096
  have step65 : BeforeReturn s64 [plain c 65] s65 :=
    retireSilent h (site 65) (siteListed 65) at64 rfl rfl .a7 4096
      (regLui 1 .a7 rfl)
  let s66 := writeAt c s65 236 .a7 2520
  have at66 := writeAtSite at65 236 .a7 2520
  have step66 : BeforeReturn s65 [plain c 66] s66 :=
    retireSilent h (site 66) (siteListed 66) at65 rfl rfl .a7 2520
      (regAddi (-1576) .a7 .a7 4096 (by (try dsimp only [s65, s64]); layout_reg) rfl)
  let s67 := writeAt c s66 240 .a1 (x * 2520)
  have at67 := writeAtSite at66 240 .a1 (x * 2520)
  have step67 : BeforeReturn s66 [plain c 67] s67 :=
    retireSilent h (site 67) (siteListed 67) at66 rfl rfl .a1 (x * 2520)
      (regMul .t0 .a7 .a1 x 2520 (by (try dsimp only [s66, s65, s64]); layout_reg; exact rx) (by (try dsimp only [s66, s65, s64]); layout_reg) rfl)
  let s68 := writeAt c s67 244 .a7 1480
  have at68 := writeAtSite at67 244 .a7 1480
  have step68 : BeforeReturn s67 [plain c 68] s68 :=
    retireSilent h (site 68) (siteListed 68) at67 rfl rfl .a7 1480
      (regAddi 1480 .zero .a7 0 rfl rfl)
  let s69 := writeAt c s68 246 .a1 stream
  have at69 := writeAtSite at68 246 .a1 stream
  have step69 : BeforeReturn s68 [plain c 69] s69 :=
    retireSilent h (site 69) (siteListed 69) at68 rfl rfl .a1 stream
      (regAdd .a1 .a7 .a1 (x * 2520) 1480 (by (try dsimp only [s68, s67, s66, s65, s64]); layout_reg) (by (try dsimp only [s68, s67, s66, s65, s64]); layout_reg) rfl)
  let s70 := writeAt c s69 250 .a7 352
  have at70 := writeAtSite at69 250 .a7 352
  have step70 : BeforeReturn s69 [plain c 70] s70 :=
    retireSilent h (site 70) (siteListed 70) at69 rfl rfl .a7 352
      (regAddi 352 .zero .a7 0 rfl rfl)
  let s71 := writeAt c s70 254 .a2 (y * 352)
  have at71 := writeAtSite at70 254 .a2 (y * 352)
  have step71 : BeforeReturn s70 [plain c 71] s71 :=
    retireSilent h (site 71) (siteListed 71) at70 rfl rfl .a2 (y * 352)
      (regMul .t1 .a7 .a2 y 352 (by (try dsimp only [s70, s69, s68, s67, s66, s65, s64]); layout_reg; exact ry) (by (try dsimp only [s70, s69, s68, s67, s66, s65, s64]); layout_reg) rfl)
  let s72 := writeAt c s71 256 .a2 (y * 352 + stream)
  have at72 := writeAtSite at71 256 .a2 (y * 352 + stream)
  have step72 : BeforeReturn s71 [plain c 72] s72 :=
    retireSilent h (site 72) (siteListed 72) at71 rfl rfl .a2 (y * 352 + stream)
      (regAdd .a2 .a1 .a2 (y * 352) stream (by (try dsimp only [s71, s70, s69, s68, s67, s66, s65, s64]); layout_reg) (by (try dsimp only [s71, s70, s69, s68, s67, s66, s65, s64]); layout_reg) rfl)
  let s73 := writeAt c s72 260 .a2 (y * 352 + stream + 63)
  have at73 := writeAtSite at72 260 .a2 (y * 352 + stream + 63)
  have step73 : BeforeReturn s72 [plain c 73] s73 :=
    retireSilent h (site 73) (siteListed 73) at72 rfl rfl .a2 (y * 352 + stream + 63)
      (regAddi 63 .a2 .a2 (y * 352 + stream) (by (try dsimp only [s72, s71, s70, s69, s68, s67, s66, s65, s64]); layout_reg) rfl)
  let s74 := writeAt c s73 264 .a2 heap
  have at74 := writeAtSite at73 264 .a2 heap
  have step74 : BeforeReturn s73 [plain c 74] s74 :=
    retireSilent h (site 74) (siteListed 74) at73 rfl rfl .a2 heap
      (maskHeap (y * 352 + stream + 63) (by (try dsimp only [s73, s72, s71, s70, s69, s68, s67, s66, s65, s64]); layout_reg) rfl)
  let s75 := writeAt c s74 268 .a0 (heap + z)
  have at75 := writeAtSite at74 268 .a0 (heap + z)
  have step75 : BeforeReturn s74 [plain c 75] s75 :=
    retireSilent h (site 75) (siteListed 75) at74 rfl rfl .a0 (heap + z)
      (regAdd .a2 .t2 .a0 heap z (by (try dsimp only [s74, s73, s72, s71, s70, s69, s68, s67, s66, s65, s64]); layout_reg) (by (try dsimp only [s74, s73, s72, s71, s70, s69, s68, s67, s66, s65, s64]); layout_reg; exact rz) rfl)
  refine ⟨s75, step64.join (step65.join (step66.join (step67.join (step68.join (step69.join (step70.join (step71.join (step72.join (step73.join (step74.join (step75))))))))))), at75, ?_, ?_⟩
  · simp only [s75, s74, s73, s72, s71, s70, s69, s68, s67, s66, s65, s64, memory_writeAt]
  · change computed c s75
    simp only [computed, s75, s74, s73, s72, s71, s70, s69, s68, s67, s66, s65, s64]
    layout_reg
    simp only [streamEq, heapEq, ← st, ← hp, ← sz, BitVec.ofNat_toNat, totalWord]
    all_goals simp

end Quic.Layout.RISCV64
