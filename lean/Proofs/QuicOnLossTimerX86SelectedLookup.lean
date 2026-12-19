import Proofs.QuicOnLossTimerX86Found
import Proofs.QuicOnLossTimerX86SelectedSend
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

def selectedRecvLog (p : Buffers) : List Event :=
  [⟨p.entry + 407, 5, [(.read, frameBase p + 56,8)]⟩,
   ⟨p.entry + 412, 4, []⟩]

theorem selectedRecvScope (e : Loaded load a) :
    Scoped os.profile a.b (selectedRecvLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 407) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b + 56,8) from .inr (.inr (Geometry.inStack (frameStore e 56 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 412) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem selectedRecv {u : Cpu} (e : Loaded load a)
    (h : SpaceBack a .selected x u s) :
    ∃ t, Runs a (selectedRecvLog a.b) s t ∧ Found a x 416 u t := by
  have c := h.ready
  have out := e.geometry.pnOutput
  have pc := c.here
  have p : At a s 407 := by
    have off : afterLookup os .selected = 407 := by cases os <;> rfl
    rw [off] at pc;exact pc
  have addr : s.regs.rsp + 56 = a.b.pnOutput os.profile := by rw [c.sp,pnOutputAddr]
  have result : s.mem.readSize .q (s.regs.rsp+56) = Space.Registered.result x := by
    rw [addr,read_word _ _ out.fit,h.result]
  let u104 := op488b442438 s
  have r103 := site103 e p
  have p104 : At a u104 412 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u105 := op488d0403 u104
  have r104 := site104 e p104
  have p105 : At a u105 416 := by
    refine ⟨?_,p104.live,p104.frame⟩
    change u104.rip + 4 = _
    rw [p104.pc,BitVec.add_assoc]
    rfl
  have run := r103.append (r104)
  simp only [observe,p.pc,p104.pc,List.cons_append,List.nil_append] at run
  refine ⟨u105,?_,⟨⟨⟨p105,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,
    h.keeps,?_⟩⟩
  · simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,c.sp,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · change s.regs.rbx + s.mem.readSize .q (s.regs.rsp+56) = _
    rw [c.conn,result];rfl

theorem selectedLookup (e : Loaded load a) (z : SpaceEnv a)
    (c : Ready a s 387) (value : s.regs.r13 = x) (valid : Space.Registered.validIndex x) :
    ∃ t, ViaLookup a .selected (selectedSendLog a.b) (selectedRecvLog a.b) s t ∧
      Found a x 416 s t := by
  obtain ⟨u,ru,d⟩ := selectedSend e z c value valid
  obtain ⟨v,rv,back,len,foot⟩ := d.child.invoke e z d.anchor
  obtain ⟨t,rt,found⟩ := selectedRecv e back
  exact ⟨t,⟨selectedSendScope e,selectedRecvScope e,u,v,ru,d.current,rv,len,foot,rt⟩,
    found.ready,d.keeps.trans found.keeps,found.value⟩

end Quic.OnLossTimer.X86_64
