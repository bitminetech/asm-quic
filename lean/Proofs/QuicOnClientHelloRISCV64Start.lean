import Proofs.QuicOnClientHelloRISCV64Fetch
import Proofs.QuicOnClientHelloScope
import Proofs.QuicTPWriteRISCV64Frame

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnClientHello.Registered
open Quic.TPWrite.RISCV64 (xregRead addi ValidReg)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

theorem decode_stack (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 0).run s = .ok (.C_ADDI16SP (-11)) s := by
  change (encdec_compressed_backwards 0x7171).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, zca, ↓reduceIte]
  all_goals rfl

def pushed (b : Buffers) (s : RAMMachine) :=
  put (put s .nextPC (b.entry + 2)) .x2 (b.fp .linuxRV)

theorem first {b : Buffers} {s : RAMMachine} {mapping : LinuxMapping}
    (g : Geometry .linuxRV b) (align : b.entry.toNat % 2 = 0)
    (pc : s.regs.get? .PC = some b.entry) (sp : s.regs.get? .x2 = some b.sp)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (grant : InitialFetchGranules mapping s b.entry (halfword 0) (halfword 2)) :
    Path engine .linuxRV b [observe b.entry 0 s] s (put (pushed b s) .PC (b.entry + 2)) ∧
    permitted .linuxRV b (observe b.entry 0 s) ∧
    (put (pushed b s) .PC (b.entry + 2)).regs.get? .x2 = some (b.fp .linuxRV) := by
  have reg : ValidReg 2 := .inr (.inl rfl)
  have read := xregRead (put s .nextPC (b.entry + 2)) 2 reg b.sp (by
    change (put s .nextPC (b.entry + 2)).regs.get? .x2 = some b.sp
    rw [read_put_other _ _ _ _ (by decide),sp])
  have effect : (executeLeaf (.C_ADDI16SP (-11))).run (put s .nextPC (b.entry + 2)) =
      .ok (.Retire_Success ()) (pushed b s) := by
    have h := addi _ (-176) _ 2 b.sp reg read
    unfold pushed Buffers.fp
    rw [BitVec.sub_eq_add_neg]
    exact h
  have next : (pushed b s).regs.get? .nextPC = some (b.entry+2) := by
    rw [pushed,read_put_other _ _ _ _ (by decide),read_put]
  refine ⟨?_,?_,?_⟩
  · have step := wrapperAt (off := 0) (mapping := mapping) (s := s) (after := pushed b s)
      g align (by decide) (by simpa using pc) zca _ (decode_stack s zca)
      (by simpa using grant) (b.entry+2) (by simpa using effect) next (.nil _)
    simpa using step
  · have w : 0 < fetchWidth b.entry 0 ∧ fetchWidth b.entry 0 ≤ 4 := by
      unfold fetchWidth; split <;> decide
    have h := g.observed (d := 0) (w := fetchWidth b.entry 0)
      (by change 0 + _ ≤ 1482; omega) w.1 noAccess
    simpa [observe] using h
  · rw [read_put_other _ _ _ _ (by decide),pushed,read_put]

end Quic.OnClientHello.RISCV64
