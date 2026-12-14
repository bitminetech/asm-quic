import Proofs.QuicLayoutRVCompute
import Proofs.QuicLayoutRVOutput

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 32768
set_option maxHeartbeats 450000

attribute [local irreducible] readWord byteAt word

def storeTrace (c : Context) : List Observation :=
  [writeEvent c 76 0, plain c 77, writeEvent c 78 8, writeEvent c 79 16, writeEvent c 80 24]

private theorem patchCongr {a b : RAMMachine} (eq : a.mem = b.mem) (ptr v : Address) :
    (patchWord a ptr v).mem = (patchWord b ptr v).mem := by
  unfold patchWord
  generalize List.range 8 = xs
  induction xs generalizing a b with
  | nil => exact eq
  | cons i xs ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [patchRAM, eq]

private theorem storeMem {a b : RAMMachine} (eq : a.mem = b.mem) (c : Context)
    (next field : Nat) (v p : Address) (pos : c.physical + BitVec.ofNat 64 field = p) :
    (storeAt c a next field v).mem = (patchWord b p v).mem := by
  subst p
  change (patchWord (staged c a next) _ _).mem = _
  exact patchCongr (by exact eq) _ _

attribute [local irreducible] patchWord storeAt

theorem publish {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : resultSize ≤ (key entry.context).outputExtent)
    (s : RAMMachine) (start : AtSite entry.context s 268) (regs : computed entry.context s)
    (same : s.mem = entry.machine.mem) :
    ∃ t, BeforeReturn s (storeTrace entry.context) t ∧ AtSite entry.context t 282 ∧
      t.mem = finalMemory entry.context entry.machine (.layout (calculate (cfg entry.context))) := by
  let c := entry.context
  let res := calculate (cfg c)
  let total := BitVec.ofNat 64 res.stateSize
  let streams := BitVec.ofNat 64 res.streamOffset
  let heap := BitVec.ofNat 64 res.heapOffset
  obtain ⟨ptr,size,table,area⟩ := regs
  let a := storeAt c s 270 0 total
  have aa : AtSite c a 270 := storeAtSite h start 270 0 (by decide) room total
  have ra : BeforeReturn s [writeEvent c 76 0] a :=
    retireObservedStore h (site 76) (siteListed 76) start rfl .a0 .a3 total size ptr
      0 (by decide) room 0 rfl rfl
  let b := writeAt c a 274 .a7 1480
  have ab : AtSite c b 274 := writeAtSite aa 274 .a7 1480
  have rb : BeforeReturn a [plain c 77] b :=
    retireSilent h (site 77) (siteListed 77) aa rfl rfl .a7 1480 (regAddi 1480 .zero .a7 0 rfl rfl)
  let d := storeAt c b 278 8 1480
  have ad : AtSite c d 278 := storeAtSite h ab 278 8 (by decide) room 1480
  have rd : BeforeReturn b [writeEvent c 78 8] d :=
    retireObservedStore h (site 78) (siteListed 78) ab rfl .a7 .a3 1480
      (by (try dsimp only [b]); layout_reg) (by (try dsimp only [b,a]); layout_reg; exact ptr)
      8 (by decide) room 8 rfl rfl
  let e := storeAt c d 280 16 streams
  have ae : AtSite c e 280 := storeAtSite h ad 280 16 (by decide) room streams
  have re : BeforeReturn d [writeEvent c 79 16] e :=
    retireObservedStore h (site 79) (siteListed 79) ad rfl .a1 .a3 streams
      (by (try dsimp only [d,b,a]); layout_reg; exact table) (by (try dsimp only [d,b,a]); layout_reg; exact ptr)
      16 (by decide) room 16 rfl rfl
  let f := storeAt c e 282 24 heap
  have af : AtSite c f 282 := storeAtSite h ae 282 24 (by decide) room heap
  have rf : BeforeReturn e [writeEvent c 80 24] f :=
    retireObservedStore h (site 80) (siteListed 80) ae rfl .a2 .a3 heap
      (by (try dsimp only [e,d,b,a]); layout_reg; exact area) (by (try dsimp only [e,d,b,a]); layout_reg; exact ptr)
      24 (by decide) room 24 rfl rfl
  refine ⟨f, ra.join (rb.join (rd.join (re.join rf))), af, ?_⟩
  have ma := storeMem same c 270 0 total c.physical (BitVec.add_zero _)
  have mb := (memory_writeAt c a 274 .a7 1480).trans ma
  have md := storeMem mb c 278 8 1480 (c.physical + 8) rfl
  have me := storeMem md c 280 16 streams (c.physical + 8 + 8) (by rw [BitVec.add_assoc]; rfl)
  change f.mem = (publishWords entry.machine c.physical [total, 1480, streams, heap]).mem
  simp only [publishWords]
  exact storeMem me c 282 24 heap (c.physical + 8 + 8 + 8) (by simp only [BitVec.add_assoc]; rfl)

end Quic.Layout.RISCV64
