import Proofs.QuicShellNowX86Arithmetic
import Proofs.QuicShellNowX86Saved

namespace Quic.ShellNow.X86_64
open Quic.Baseline
open Quic.Winsock (plus reads)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Quic.Winsock.X86_64 (CoreKeep ABI)
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsX86} {p : Key} {s t u : Cpu} {es : List Event}


theorem values (e : Loaded l p s) {r : Reading} {x v : Cpu}
    (first : Reply .counter p (counterEntry s) r.ticks x)
    (ready₁ : Native .counter p (counterEntry s))
    (reply : Reply .frequency p (frequencyEntry x) r.frequency v)
    (ready : Native .frequency p (frequencyEntry x)) :
    v.mem.readSize .q (v.regs.rsp+32) = r.ticks ∧
    v.mem.readSize .q (v.regs.rsp+40) = r.frequency := by
  have one := first.written
  have two := reply.written
  rw [ready₁.2.2.2.2.2.2.1] at one
  rw [ready.2.2.2.2.2.2.1] at two
  have spx : x.regs.rsp = p.frame .x86 := by
    rw [first.sp,ready₁.2.2.1];exact BitVec.sub_add_cancel _ _
  have spv : v.regs.rsp = p.frame .x86 := by
    rw [reply.sp,ready.2.2.1];exact BitVec.sub_add_cancel _ _
  have keep := callPreserves x
  rw [spx] at keep
  rw [spv]
  exact ⟨(ticksHeld e.geometry reply).trans (keep.trans one),two⟩

theorem compute (v : Cpu) {r : Reading} (ok : Valid r)
    (x : v.mem.readSize .q (v.regs.rsp+32) = r.ticks)
    (y : v.mem.readSize .q (v.regs.rsp+40) = r.frequency) :
    let t := op9 (op8 (op7 v))
    (∃ pair, Value.divPairU .q t.regs.rdx t.regs.rax (t.mem.readSize .q (t.regs.rsp+40)) = some pair) ∧
    (op10 t).regs.rax = result r := by
  let t := op9 (op8 (op7 v))
  have eq : Value.divPairU .q t.regs.rdx t.regs.rax (t.mem.readSize .q (t.regs.rsp+40)) =
      some (result r, BitVec.ofNat 64 (r.ticks.toNat * 1000000 % r.frequency.toNat)) := by
    let pair := Value.mulPair .q (v.mem.readSize .q (v.regs.rsp+32)) 1000000
    change Value.divPairU .q pair.2 pair.1 (v.mem.readSize .q (v.regs.rsp+40)) = _
    unfold pair
    rw [x,y]
    exact wideDivide ok
  exact ⟨⟨_,eq⟩,by change (op10 t).regs.rax = _;simp only [op10,eq];rfl⟩

end Quic.ShellNow.X86_64
