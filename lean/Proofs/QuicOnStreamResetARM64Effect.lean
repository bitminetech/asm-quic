import Proofs.QuicOnStreamResetARM64Setup

namespace Quic.OnStreamReset.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Slot.Registered (Agrees)
set_option linter.unusedSimpArgs false

theorem effect {k} (a : Lookup.ARM64.Call os k)
    (h : Lookup.Witness (Lookup.ARM64.model os k) a t es) :
    Lookup.ARM64.Kept a t ∧ t.mem.read64 a.d.b.output = a.d.v.answer := by
  obtain ⟨v,xs,r⟩ := Lookup.ARM64.invoke (Lookup.ARM64.launched a)
  obtain ⟨path,abi⟩ := Lookup.ARM64.exitRun a r
  have ret : Lookup.Returned (Lookup.ARM64.model os k) a (Lookup.ARM64.finish a v) :=
    ⟨(((Lookup.ARM64.setupRun a).append r.path).append path).first,abi.2.1⟩
  have eq : t = Lookup.ARM64.finish a v := First.unique h.first ret
  rw [eq]
  refine ⟨Lookup.ARM64.keptAfter a (t := v) r,?_⟩
  change v.mem.read64 a.d.b.output = _
  rw [r.effects.1,(Lookup.ARM64.launched a).agrees.answer]
  exact Slot.ARM64.word_roundtrip _ _ _

variable (c)
noncomputable abbrev invoked := child (ready c)
abbrev Back (t : State) (es : List Obs) := Ran c (invoked c) t es

theorem changes (h : Back c t es) :
    MemoryFrame (Lookup.mutableAt os.profile c.d.d.b) (launch c).mem t.mem :=
  (effect (invoked c) h.run).1

theorem after (h : Back c t es) : Private c t := by
  refine (ready c).mem.trans ((changes c h).weaken ?_)
  rintro x (o | f)
  · exact c.loans.outputIn.sub o
  · exact c.loans.privateIn.sub f

theorem resultWord (h : Back c t es) : t.mem.read64 (c.d.base+16) = c.d.d.v.answer := by
  rw [← outputEq c,h.same.2.2.answer]
  exact (effect (invoked c) h.run).2

end Quic.OnStreamReset.ARM64
