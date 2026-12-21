import Proofs.QuicOnAckX86GrowthSpan

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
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
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt}


theorem AtGrowth.entry (h : AtGrowth a m slots row s) (e : Loaded l a) (z : GrowthImage a) :
    CCAckedRFC.X86_64.LoadedEntry (growthOS os) (growthLoad (a.calls (Call.grow.index os.profile))) s := by
  have g := e.geometry
  have src : inside (a.b.scratch os.profile) (sentPtr os.profile a.b) 8 :=
    g.frameWord (off := detectArgOffset os.profile) (by cases os <;> decide) (by decide)
  have sz : inside (a.b.scratch os.profile) (sizePtr os.profile a.b) 8 :=
    g.frameWord (off := detectArgOffset os.profile+8) (by cases os <;> decide) (by decide)
  have flag : inside (a.b.scratch os.profile) (underusedPtr os.profile a.b) 8 :=
    g.frameWord (off := underusedSlot os.profile) (by cases os <;> decide) (by decide)
  have align : (childSP os.profile a.b).toNat % 16 = 8 :=
    g.nested_aligned.trans (by cases os <;> rfl)
  have conn : CCAcked.X86_64.cc s = growthPtr a.b := h.args.conn
  have under : CCAckedRFC.X86_64.underusedPtr s = underusedPtr os.profile a.b := h.args.flag
  have first := subvalid z.valid z.gateSpan
  have second := subvalid z.valid z.bodySpan
  have gateApart := g.growthApart first (fun _ hv => (z.fixed _ (submem z.gateSpan hv)).1)
  have bodyApart := g.growthApart second (fun _ hv => (z.fixed _ (submem z.bodySpan hv)).1)
  have ret := returnHit e
  have canonicalRead {addr : Address} (hit : inside (a.b.scratch os.profile) addr 8) :
      ∀ i < 8, canonical (CCAcked.relativeAddress addr i) = true :=
    fun _ hi => (e.readable _ (.inr (.inr (.inr (offset_in g.stack
      (subinside (Geometry.scratchStack _ _) hit) hi))))).2
  refine ⟨?_,?_,?_⟩
  · rw [growthTarget e]
    refine ⟨h.pc,h.gate z,z.valid,?_,?_,?_,?_,?_,?_⟩
    · rw [conn];exact gateApart
    · exact fun _ hi => (z.executable _ (offset_in z.valid z.gateSpan hi)).2
    · rw [under];exact g.growthUnderused
    · rw [conn,under];exact g.growthStack flag
    · rw [under];exact canonicalRead flag
    let t := { s with rip := CCAckedRFC.X86_64.bodyBase (a.b.child .growth) }
    change CCAcked.X86_64.Entry _ t
    have cc : CCAcked.X86_64.cc t = growthPtr a.b := h.args.conn
    have send : CCAcked.X86_64.sentPtr t = sentPtr os.profile a.b := h.args.sent
    have amount : CCAcked.X86_64.sizePtr t = sizePtr os.profile a.b := h.args.size
    have sp : t.regs.rsp = childSP os.profile a.b := h.sp
    refine ⟨h.body z,rfl,h.live,?_,second,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.direction⟩
    · rw [sp];exact align
    · rw [cc];exact g.growthState
    · rw [send];exact g.growthSent
    · rw [amount];exact g.growthSize
    · rw [sp];exact ⟨by omega,subvalid g.scratch ret⟩
    · rw [cc];exact bodyApart
    · rw [cc,send];exact g.growthStack src
    · rw [cc,amount];exact g.growthStack sz
    · rw [cc,sp];exact g.growthStack ret
    · exact fun _ hi => (z.executable _ (offset_in z.valid z.bodySpan hi)).2
    · rw [cc];exact fun _ hi => (e.readable _ (.inl (offset_in g.state g.growthHit hi))).2
    · rw [send];exact canonicalRead src
    · rw [amount];exact canonicalRead sz
    · rw [sp];exact canonicalRead ret
    · change canonical (s.mem.readSize .q s.regs.rsp) = true
      rw [h.link]
      exact (e.executable _ (g.site (d := 819) (by rw [size os];decide))).2
  · change CCAckedRFC.Registered.LinkedCall (growthOS os).profile (growthLoad (a.calls (Call.grow.index os.profile))) s.mem.read (CCAcked.X86_64.cc s)
    rw [conn]
    have link := h.linked e
    cases os <;> exact link
  · have done := h.link.trans (resume_eq e .grow)
    cases os <;> exact done

end Quic.OnAck.X86_64
