import Proofs.QuicFrameAckX86PairGrant

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.Vget (relativeAddress Apart AlignedExtent)
open Quic.TPRead (Stores)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.FrameAck.Registered.PairCall (stack output key site loan)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {wire : Wire}

def pairLoad (os : OS) : Load os.profile → Load (pairOS os).profile := by
  cases os <;> exact id

def pairPublic (a : Invocation os) (s : Cpu) :=
  V2.Registered.publicKey (a.calls (site os.profile)) s.regs.rsp s.regs.rdi s.regs.rsi
    s.regs.rdx (s.mem.readSize .q s.regs.rsi) s.mem.read

theorem pairInvoke (e : Loaded l a) (d : PairGrant l a) (z : SingleGrant a)
    (h : PairReady a s wire) :
    ∃ b : V2.X86_64.Call (pairOS os), b.s = s ∧ b.l = pairLoad os (a.calls (site os.profile)) ∧
      b.key = key os.profile a.b wire ∧ b.bytes = window .extra wire := by
  have eq : ∀ v, untouched os.profile a.b v → s.mem.read v = a.initial.mem.read v :=
    fun v hv => h.frame v hv.notWritable
  have publicEq : pairPublic a s = key os.profile a.b wire := by
    rw [pairPublic,h.size,h.sp,h.input,h.capacity,h.dest]
    exact PairCall.identify e.incoming.1 e.located e.link h.data
  have data : Vget.wireBytes (s.mem.readSize .q s.regs.rsi) s.mem.read s.regs.rdi = window .extra wire := by
    rw [h.size,h.input]
    exact PairCall.input h.data
  have layout : PairCall.Layout os.profile a.b (pairPublic a s) :=
    publicEq.symm ▸ PairCall.layout os.profile a.b wire
  have owned := layout.owned e.geometry a.executable
  have linked := d.images.loaded e.geometry e.located e.link eq
  rw [← layout.frameEq] at linked
  have ptr : s.regs.rdx = arg os.profile a.b 24 := h.dest
  unfold output at linked
  rw [← ptr] at linked
  have base : a.b.child .pair = (a.calls (site os.profile)).actualEntry := Call.extra.target e.located
  have lr := h.returning.trans ((pairReturn a).trans (PairCall.resume e.incoming.1 e.located e.link).symm)
  have grants := pairGrants e d z wire
  rw [← publicEq] at grants
  have pc := h.pc.trans base
  have image : V2.X86_64.Image (a.calls (site os.profile)).actualEntry s := by
    rw [← base]
    intro i hi
    rw [getElem!_pos V2.X86_64.image i hi]
    exact d.images.pair.stable eq i hi
  have dec := z.image _ h.frame
  rw [← PairCall.leaf e.located e.link] at dec
  cases os <;> exact ⟨⟨_,s,_,owned,linked,grants,pc,h.live,h.direction,image,dec,lr⟩,rfl,rfl,publicEq,data⟩

end Quic.FrameAck.X86_64
