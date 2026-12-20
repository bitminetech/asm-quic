import Proofs.QuicStreamOutX86GateExit
import Proofs.QuicStreamOutX86GateSetup
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutX86GateImage
import Proofs.QuicStreamOutX86GateStores

namespace Quic.StreamOut.X86_64
variable {ctx : Registered.GateContext}
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {t : Cpu}

open Quic.StreamFree.Registered (wordAt)

variable {ring : Load os.profile}

theorem enterGate (e : Loaded l a) (z : GateImage a ring)
    (before : BeforeGate a s ctx.c ctx.n ctx.before)
    (values : GateValues a.b ctx.before ctx.gate) :
    ∃ t, Path engine os.profile a.b [callEvent os.profile a.b (gateCall ctx.c)] s t ∧ LiveGate a t ctx := by
  have h := before.active
  have dest : canonical (a.b.child (gateCall ctx.c).kind) = true := by
    rw [gateKind];exact (gateCanonical e z).1
  have path := invokePath (gateCall ctx.c) e h.frame h.pc h.live h.sp dest
  have top : childSP os.profile a.b = a.b.fp os.profile-8 := by
    rw [childSP,show os.profile.stack = 8 by cases os <;> rfl]
    rfl
  let t := invoke a.b (gateCall ctx.c) s
  have sp : t.regs.rsp = childSP os.profile a.b := by
    change s.regs.rsp-8 = _
    rw [h.sp,top]
  have g := e.geometry
  have low : (childSP os.profile a.b).toNat + 8 ≤ (a.b.fp os.profile).toNat := by
    have bound := g.below
    have fs := g.fp_nat
    have st : os.profile.stack = 8 := by cases os <;> rfl
    rw [childSP,g.nested_sp,st]
    unfold writable depth at bound
    rw [st] at bound
    omega
  have wr : writes os.profile a.b (childSP os.profile a.b) 8 := by rw [top];exact returnWord e
  obtain ⟨frame,mem⟩ := store_at e h.frame (t := t) (w := resume a.b (gateCall ctx.c)) wr (by rw [← sp];rfl)
  have hit : Quic.HeapFree.Registered.inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
    have st : os.profile.stack = 8 := by cases os <;> rfl
    simp only [Quic.HeapFree.Registered.inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
    have := g.below
    have := g.fp_nat
    unfold writable depth at *
    rw [st] at *
    omega
  have ret : t.mem.readSize .q t.regs.rsp = resume a.b (gateCall ctx.c) := by
    rw [sp,Quic.TPWrite.X86_64.read_word _ _ (Quic.StreamFree.Registered.subvalid g.scratch hit)]
    change Quic.StreamFree.Registered.wordAt (bytes t.mem) (childSP os.profile a.b) = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  exact ⟨t,path,frame,congrArg a.b.child (gateKind ctx.c),ret,before.bank.below hit low mem,values,sp,h.arena,h.packet,h.stream,h.connection,
    h.cursor,h.limit,before.arg0,before.arg1,before.arg2,before.arg3,before.arg4,h.live,h.direction,h.ambient⟩

theorem throughGate (e : Loaded l a) (z : GateImage a ring) (rest : Children Cpu)
    (ctx : GateContext) (h : Active a s (guardExit ctx.c .gate) ctx.n)
    (bank : Installed os.profile a.b ctx.before (bytes s.mem) (controlSlots a))
    (values : GateValues a.b ctx.before ctx.gate) :
    let obs := MayElicit.Contract.planned os.profile (gateKey os.profile a.b ring ctx.c)
    ∃ t, Route engine os.profile a.b (gateChildren a ring rest)
      ((gateSetupLog os.profile a.b ctx.c).map Observation.step ++
        ([callEvent os.profile a.b (gateCall ctx.c)].map Observation.step ++
          [.nested .admission (.inl obs)])) s t ∧
      AfterGate a t ctx ∧ obs.length = MayElicit.Resources.steps os.profile := by
  obtain ⟨u,setup,ready,scope⟩ := gateSetup e ctx.c h bank
  obtain ⟨v,call,live⟩ := enterGate (ctx := ctx) e z ready values
  obtain ⟨t,run,done,len⟩ := runGate e live (grantedGate e z live) rest
  exact ⟨t,.append (.block setup scope)
    (.append (.block call (callScope e (gateCall ctx.c))) run),gateExit e live done,len⟩

end Quic.StreamOut.X86_64
