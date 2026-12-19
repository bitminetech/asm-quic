import Proofs.QuicOnLossTimerARM64Found
import Proofs.QuicOnLossTimerARM64KeysSend
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

def keysRecvLog (p : Buffers) : List Event :=
  [⟨p.entry + 352, 4, [(.read, frameBase p + 120,8)]⟩,
   ⟨p.entry + 356, 4, []⟩]

theorem keysRecvScope (e : Loaded load a) :
    Scoped os.profile a.b (keysRecvLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 352) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b + 120,8) from .inr (.inr (Geometry.inStack (frameStore e 120 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 356) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem keysRecv {u : State} (e : Loaded load a)
    (h : SpaceBack a .keys x u s) :
    ∃ t, Runs a (keysRecvLog a.b) s t ∧ Found a x 360 u t := by
  have c := h.ready
  have out := e.geometry.pnOutput
  have pc := c.here
  have p : At a s 352 := by
    have off : afterLookup os .keys = 352 := by cases os <;> rfl
    rw [off] at pc;exact pc
  have addr : s.sp + 120 = a.b.pnOutput os.profile := by rw [c.sp,pnOutputAddr]
  have result : s.mem.read64 (s.sp+120) = Space.Registered.result x := by
    rw [addr,read_word _ _ out.fit,h.result]
  let u89 := opf9403fe0 s
  have r88 := site88 e p (aligned_sp e c.sp) (by rw [addr];exact p.frame.read e _ _ (.inr (.inr out.read)))
  have p89 : At a u89 356 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u90 := op8b000260 u89
  have r89 := site89 e p89
  have p90 : At a u90 360 := by
    refine ⟨?_,p89.live,p89.frame⟩
    change u89.pc + 4 = _
    rw [p89.pc,BitVec.add_assoc]
    rfl
  have run := r88.append (r89)
  refine ⟨u90,?_,⟨⟨⟨p90,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,
    h.keeps,?_⟩⟩
  · simp only [observe,c.sp,List.cons_append,List.nil_append] at run
    exact run
  · change reg s 19 + s.mem.read64 (s.sp+120) = _
    rw [c.conn,result];rfl

theorem keysLookup (e : Loaded load a) (z : SpaceEnv a)
    (c : Ready a s 332) (value : 1 = x) (valid : Space.Registered.validIndex x) :
    ∃ t, ViaLookup a .keys (keysSendLog a.b) (keysRecvLog a.b) s t ∧
      Found a x 360 s t := by
  obtain ⟨u,ru,d⟩ := keysSend e c value valid
  obtain ⟨v,rv,back,len,foot⟩ := d.child.invoke e z d.anchor
  obtain ⟨t,rt,found⟩ := keysRecv e back
  exact ⟨t,⟨keysSendScope e,keysRecvScope e,u,v,ru,d.current,rv,len,foot,rt⟩,
    found.ready,d.keeps.trans found.keeps,found.value⟩

end Quic.OnLossTimer.ARM64
