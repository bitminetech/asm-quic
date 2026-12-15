import Proofs.QuicOnStreamResetX86_64Setup

namespace Quic.OnStreamReset.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Slot.Registered (Agrees)
set_option linter.unusedSimpArgs false

theorem effect {k} (a : Lookup.X86_64.Call os k)
    (h : Lookup.Witness (Lookup.X86_64.model os k) a t es) :
    Lookup.X86_64.Kept a t ∧ t.mem.readSize .q a.d.b.output = a.d.v.answer := by
  obtain ⟨v,xs,r⟩ := Lookup.X86_64.invoke (Lookup.X86_64.launched a)
  obtain ⟨path,abi⟩ := Lookup.X86_64.exitRun a r
  have ret : Lookup.Returned (Lookup.X86_64.model os k) a (Lookup.X86_64.finish a v) :=
    ⟨(((Lookup.X86_64.setupRun a).append r.path).append path).first,abi.2.1⟩
  have eq : t = Lookup.X86_64.finish a v := First.unique h.first ret
  rw [eq]
  refine ⟨Lookup.X86_64.keptAfter a (t := v) r,?_⟩
  change v.mem.readSize .q a.d.b.output = _
  rw [r.effects.1,(Lookup.X86_64.launched a).agrees.answer]
  exact Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _

variable (c)
noncomputable abbrev invoked := child (ready c)
abbrev Back (t : Cpu) (es : List Obs) := Ran c (invoked c) t es

theorem changes (h : Back c t es) :
    MemoryFrame (Lookup.mutableAt os.profile c.d.d.b) (launch c).mem t.mem :=
  (effect (invoked c) h.run).1

theorem after (h : Back c t es) : Private c t := by
  refine (ready c).mem.trans ((changes c h).weaken ?_)
  rintro x (o | f)
  · exact c.loans.outputIn.sub o
  · exact c.loans.privateIn.sub f

theorem resultWord (h : Back c t es) : t.mem.readSize .q c.d.base = c.d.d.v.answer := by
  rw [← outputEq c,h.same.2.2.answer]
  exact (effect (invoked c) h.run).2

end Quic.OnStreamReset.X86_64
