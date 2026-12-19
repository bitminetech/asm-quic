import Proofs.QuicOnLossTimerX86Found
import Proofs.QuicOnLossTimerX86LossSend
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

def lossRecvLog (p : Buffers) : List Event :=
  [⟨p.entry + 49, 5, [(.read, frameBase p + 56,8)]⟩,
   ⟨p.entry + 54, 4, []⟩]

theorem lossRecvScope (e : Loaded load a) :
    Scoped os.profile a.b (lossRecvLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 49) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b + 56,8) from .inr (.inr (Geometry.inStack (frameStore e 56 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 54) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossRecv {u : Cpu} (e : Loaded load a)
    (h : SpaceBack a .loss x u s) :
    ∃ t, Runs a (lossRecvLog a.b) s t ∧ Found a x 58 u t := by
  have c := h.ready
  have out := e.geometry.pnOutput
  have pc := c.here
  have p : At a s 49 := by
    have off : afterLookup os .loss = 49 := by cases os <;> rfl
    rw [off] at pc;exact pc
  have addr : s.regs.rsp + 56 = a.b.pnOutput os.profile := by rw [c.sp,pnOutputAddr]
  have result : s.mem.readSize .q (s.regs.rsp+56) = Space.Registered.result x := by
    rw [addr,read_word _ _ out.fit,h.result]
  let u17 := op488b442438 s
  have r16 := site16 e p
  have p17 : At a u17 54 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u18 := op488d0403 u17
  have r17 := site17 e p17
  have p18 : At a u18 58 := by
    refine ⟨?_,p17.live,p17.frame⟩
    change u17.rip + 4 = _
    rw [p17.pc,BitVec.add_assoc]
    rfl
  have run := r16.append (r17)
  simp only [observe,p.pc,p17.pc,List.cons_append,List.nil_append] at run
  refine ⟨u18,?_,⟨⟨⟨p18,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,
    h.keeps,?_⟩⟩
  · simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,c.sp,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · change s.regs.rbx + s.mem.readSize .q (s.regs.rsp+56) = _
    rw [c.conn,result];rfl

theorem lossLookup (e : Loaded load a) (z : SpaceEnv a)
    (c : Ready a s 29) (value : s.regs.rbp = x) (valid : Space.Registered.validIndex x) :
    ∃ t, ViaLookup a .loss (lossSendLog a.b) (lossRecvLog a.b) s t ∧
      Found a x 58 s t := by
  obtain ⟨u,ru,d⟩ := lossSend e z c value valid
  obtain ⟨v,rv,back,len,foot⟩ := d.child.invoke e z d.anchor
  obtain ⟨t,rt,found⟩ := lossRecv e back
  exact ⟨t,⟨lossSendScope e,lossRecvScope e,u,v,ru,d.current,rv,len,foot,rt⟩,
    found.ready,d.keeps.trans found.keeps,found.value⟩

end Quic.OnLossTimer.X86_64
