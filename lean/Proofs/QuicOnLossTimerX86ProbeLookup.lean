import Proofs.QuicOnLossTimerX86Found
import Proofs.QuicOnLossTimerX86ProbeSend
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

def probeRecvLog (p : Buffers) : List Event :=
  [⟨p.entry + 191, 5, [(.read, frameBase p + 56,8)]⟩,
   ⟨p.entry + 196, 4, []⟩]

theorem probeRecvScope (e : Loaded load a) :
    Scoped os.profile a.b (probeRecvLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 191) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b + 56,8) from .inr (.inr (Geometry.inStack (frameStore e 56 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeRecv {u : Cpu} (e : Loaded load a)
    (h : SpaceBack a .probe x u s) :
    ∃ t, Runs a (probeRecvLog a.b) s t ∧ Found a x 200 u t := by
  have c := h.ready
  have out := e.geometry.pnOutput
  have pc := c.here
  have p : At a s 191 := by
    have off : afterLookup os .probe = 191 := by cases os <;> rfl
    rw [off] at pc;exact pc
  have addr : s.regs.rsp + 56 = a.b.pnOutput os.profile := by rw [c.sp,pnOutputAddr]
  have result : s.mem.readSize .q (s.regs.rsp+56) = Space.Registered.result x := by
    rw [addr,read_word _ _ out.fit,h.result]
  let u51 := op488b442438 s
  have r50 := site50 e p
  have p51 : At a u51 196 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u52 := op488d0403 u51
  have r51 := site51 e p51
  have p52 : At a u52 200 := by
    refine ⟨?_,p51.live,p51.frame⟩
    change u51.rip + 4 = _
    rw [p51.pc,BitVec.add_assoc]
    rfl
  have run := r50.append (r51)
  simp only [observe,p.pc,p51.pc,List.cons_append,List.nil_append] at run
  refine ⟨u52,?_,⟨⟨⟨p52,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,
    h.keeps,?_⟩⟩
  · simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,c.sp,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · change s.regs.rbx + s.mem.readSize .q (s.regs.rsp+56) = _
    rw [c.conn,result];rfl

theorem probeLookup (e : Loaded load a) (z : SpaceEnv a)
    (c : Ready a s 168) (value : s.regs.rbp = x) (valid : Space.Registered.validIndex x) :
    ∃ t, ViaLookup a .probe (probeSendLog a.b) (probeRecvLog a.b) s t ∧
      Found a x 200 s t := by
  obtain ⟨u,ru,d⟩ := probeSend e z c value valid
  obtain ⟨v,rv,back,len,foot⟩ := d.child.invoke e z d.anchor
  obtain ⟨t,rt,found⟩ := probeRecv e back
  exact ⟨t,⟨probeSendScope e,probeRecvScope e,u,v,ru,d.current,rv,len,foot,rt⟩,
    found.ready,d.keeps.trans found.keeps,found.value⟩

end Quic.OnLossTimer.X86_64
