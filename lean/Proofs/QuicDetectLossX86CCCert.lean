import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86CCCode
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {off : Nat}

theorem CCStart.core (h : CCStart a s) (e : Loaded l a) (z : CCEnv a d) :
    CCLost.X86_64.Entry (d.load .congestion).actualEntry s := by
  let p := buffers a
  have g := e.geometry
  have bound := bound_calls e d
  have c : CCLost.X86_64.conn s = connection a := h.conn
  have time : CCLost.X86_64.nowPtr s = p.state+208 := h.now
  obtain ⟨area,extent⟩ := g.stackArgArea (initial_align e) _ (.inl rfl)
  have clock := a.input.nowField
  have sp : s.regs.rsp = p.childSP os.profile := by rw [child_sp];exact h.sp
  have size : os.profile.stack = 8 := by cases os <;> rfl
  have stack := g.child_valid
  have room := g.child_area
  rw [size] at stack room
  refine ⟨h.child z,?_,h.running,h.stack_align e,z.installed.valid,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,(congrArg Prod.fst h.fixed).trans e.directionClear⟩
  · rw [destination bound];exact h.pc
  · rw [c];exact a.input.fullExtent g
  · rw [h.sent];exact extent
  · rw [time];exact ⟨clock.aligned g,clock.valid g⟩
  · refine ⟨?_,by rw [sp];exact stack⟩
    have := h.stack_align e
    omega
  · rw [c];exact a.input.apartCode g z.installed
  · rw [c,h.sent];exact a.input.apartSlot g area
  · rw [c,time];exact a.input.apartNow g
  · rw [c,sp];exact a.input.apartSlot g (g.stack_read room)
  · exact fun _ hi => (z.executable _ (address_inside _ z.installed.valid hi)).2
  · rw [c]
    exact fun _ hi => (e.readable _ (.inl (offset_in g.stateValid (a.input.connArea g) hi))).2
  · rw [h.sent]
    exact fun _ hi => (e.readable _ (.inr (.inr (offset_in g.stackValid area hi)))).2
  · rw [time]
    exact fun _ hi => (e.readable _ (.inl (offset_in g.stateValid (clock.area g) hi))).2
  · rw [sp]
    exact fun _ hi => (e.readable _ (.inr (.inr (stack_in (offset_in g.write_valid room hi))))).2
  · rw [h.link];exact canonical_code e 664 (by decide)

theorem CCStart.ret (h : CCStart a s) (e : Loaded l a) (d : Children l) :
    s.mem.readSize .q s.regs.rsp = continuation (d.load .congestion) := by
  rw [continuation_eq (bound_calls e d)]
  exact h.link

theorem CCStart.admit (h : CCStart a s) (e : Loaded l a) (z : CCEnv a d) :
    CCLost.X86_64.LoadedEntry (ccOS os) (ccLoad (d.load .congestion)) s := by
  have core := h.core e z
  have link := h.linked e z
  have ret := h.ret e d
  have conn : CCLost.X86_64.conn s = connection a := h.conn
  rw [← conn] at link
  cases os <;> exact ⟨core,link,ret⟩

end Quic.DetectLoss.Machine.X86_64
