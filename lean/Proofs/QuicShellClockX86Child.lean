import Proofs.QuicShellClockX86Mac
import Proofs.QuicShellTimeChild

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem loadCounter {l cl : Load .windowsX86} (e : Loaded .clock .windows l p s)
    (bind : CounterImage .x86 .clock p cl s.mem.read)
    (fr : Before .windows p s.mem t.mem)
    (sp : t.regs.rsp = (p.child .clock .x86).sp) (live : t.ms = none) (df : t.flags.df = false)
    (atPC : t.rip = (p.child .clock .x86).entry)
    (ret : t.mem.readSize .q (p.child .clock .x86).sp = (p.child .clock .x86).ret) (arg : t.regs.rdi = p.arg) :
    ShellNow.X86_64.Loaded cl (p.child .clock .x86) t := by
  have ce := e.counter rfl
  have slots (q) : t.mem.readSize .q ((p.child .clock .x86).slot q) =
      (p.child .clock .x86).api q := by
    refine (MemoryFrame.read64 fr _ ?_).trans (ce.binding q)
    intro j hj
    exact bind.slots q _ (offset_in (bind.geometry.slot q)
      (show inside ((p.child .clock .x86).slotRegion q) ((p.child .clock .x86).slot q) 8 from
        ⟨Nat.le_refl _,Nat.le_refl _⟩) hj)
  refine ⟨bind.geometry,bind.move e.geometry e.linked fr,sp,live,atPC,
    df,ret,slots,ce.canonicalReturn,ce.canonicalApi,ce.canonicalCode,?_,arg⟩
  intro v hit
  rcases hit with stack | saved | ⟨q,slot⟩ | out
  · exact e.canonicalData v (.inl (childBelow e.geometry bind.depth stack).1)
  · apply e.canonicalData v
    left
    have call := e.geometry.callSlot rfl
    change (p.frame .clock .windowsX86-8).toNat ≤ v.toNat ∧
      v.toNat < (p.frame .clock .windowsX86-8).toNat+8 at saved
    exact ⟨Nat.le_trans call.1 saved.1,Nat.lt_of_lt_of_le saved.2 call.2⟩
  · exact ce.canonicalSlot q v slot
  · exact e.canonicalData v (.inr (.inr (.inr ⟨out.1,Nat.lt_of_lt_of_le out.2
      (Nat.add_le_add_left (by decide : 8 ≤ 48) _)⟩)))

end Quic.ShellTime.X86_64
