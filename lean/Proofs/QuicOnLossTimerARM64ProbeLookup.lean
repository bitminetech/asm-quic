import Proofs.QuicOnLossTimerARM64Found
import Proofs.QuicOnLossTimerARM64ProbeSend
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

def probeRecvLog (p : Buffers) : List Event :=
  [⟨p.entry + 188, 4, [(.read, frameBase p + 120,8)]⟩,
   ⟨p.entry + 192, 4, []⟩]

theorem probeRecvScope (e : Loaded load a) :
    Scoped os.profile a.b (probeRecvLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 188) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b + 120,8) from .inr (.inr (Geometry.inStack (frameStore e 120 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 192) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeRecv {u : State} (e : Loaded load a)
    (h : SpaceBack a .probe x u s) :
    ∃ t, Runs a (probeRecvLog a.b) s t ∧ Found a x 196 u t := by
  have c := h.ready
  have out := e.geometry.pnOutput
  have pc := c.here
  have p : At a s 188 := by
    have off : afterLookup os .probe = 188 := by cases os <;> rfl
    rw [off] at pc;exact pc
  have addr : s.sp + 120 = a.b.pnOutput os.profile := by rw [c.sp,pnOutputAddr]
  have result : s.mem.read64 (s.sp+120) = Space.Registered.result x := by
    rw [addr,read_word _ _ out.fit,h.result]
  let u48 := opf9403fe0 s
  have r47 := site47 e p (aligned_sp e c.sp) (by rw [addr];exact p.frame.read e _ _ (.inr (.inr out.read)))
  have p48 : At a u48 192 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u49 := op8b000260 u48
  have r48 := site48 e p48
  have p49 : At a u49 196 := by
    refine ⟨?_,p48.live,p48.frame⟩
    change u48.pc + 4 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  have run := r47.append (r48)
  refine ⟨u49,?_,⟨⟨⟨p49,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,
    h.keeps,?_⟩⟩
  · simp only [observe,c.sp,List.cons_append,List.nil_append] at run
    exact run
  · change reg s 19 + s.mem.read64 (s.sp+120) = _
    rw [c.conn,result];rfl

theorem probeLookup (e : Loaded load a) (z : SpaceEnv a)
    (c : Ready a s 168) (value : reg s 20 = x) (valid : Space.Registered.validIndex x) :
    ∃ t, ViaLookup a .probe (probeSendLog a.b) (probeRecvLog a.b) s t ∧
      Found a x 196 s t := by
  obtain ⟨u,ru,d⟩ := probeSend e c value valid
  obtain ⟨v,rv,back,len,foot⟩ := d.child.invoke e z d.anchor
  obtain ⟨t,rt,found⟩ := probeRecv e back
  exact ⟨t,⟨probeSendScope e,probeRecvScope e,u,v,ru,d.current,rv,len,foot,rt⟩,
    found.ready,d.keeps.trans found.keeps,found.value⟩

end Quic.OnLossTimer.ARM64
