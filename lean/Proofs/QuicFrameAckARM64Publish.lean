import Proofs.QuicFrameAckARM64Setup
import Proofs.QuicFrameAckARM64ResultSites
import Proofs.QuicFrameAckARM64RestoreFrame
import Proofs.QuicFrameAckOutput

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamAdvance.ARM64 (MemoryFrame)

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000


open Quic.HeapFree.Registered (Event)


variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Arm64.State} {next err : Address}

structure AtResult (a : Invocation os) (s : Arm64.State) (i : Nat) : Prop where
  frame : Framed a s
  pc : s.pc = a.b.entry + BitVec.ofNat 64 i
  sp : s.sp = a.b.fp os.profile
  live : s.status = .Running
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18
  bank : Saved os.profile a.b (bytes s.mem) (held a)

theorem Active.result {q : Input} {i : Nat}
    (h : Active a q s i) (bank : Saved os.profile a.b (bytes s.mem) (held a)) :
    AtResult a s i :=
  ⟨h.frame,h.pc,h.sp,h.live,⟨h.vectors,h.platform⟩,bank⟩

theorem AtResult.kept {i : Nat} (h : AtResult a s i)
    (e : Loaded l a) {t : Quic.HeapAlloc.Bytes}
    (out : t = finishBytes a.b (bytes s.mem) next err) :
    Saved os.profile a.b t (saved a.initial) := by
  refine finishSaved h.bank.tail.tail e.geometry ?_ out
  intro j w mem
  have fs : Registered.frame os.profile = 224 := by cases os <;> rfl
  simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rw [fs];omega

def resultLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+624,4,[(.read,cell os.profile b 208,8)]⟩,
   ⟨b.entry+628,4,[(.write,b.result,16)]⟩,
   ⟨b.entry+632,4,[]⟩]

theorem resultScope (e : Loaded l a) : Scoped os.profile a.b (resultLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 624) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,cell os.profile a.b 208,8)) (show reads os.profile a.b (cell os.profile a.b 208) 8 from
      .inr (.inr (.inr (.inr (g.frameRead (d := 208) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 628) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,a.b.result,16)) (show writes os.profile a.b a.b.result 16 from
      .inr (.inr (.inl g.outputPair))))) ?_
  refine Scoped.cons (g.observed (d := 632) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem publish (e : Loaded l a) (h : AtResult a s 624)
    (lo : reg s 9 = next) (hi : reg s 1 = err)
    (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c (((resultLog os a.b) ++ restoreLog os.profile a.b).map Observation.step) s t ∧
      restores a t ∧ reg t 0 = 0 ∧
      bytes t.mem = finishBytes a.b (bytes s.mem) next err := by
  have g := e.geometry
  have bank := h.bank.value 208 a.b.result (by simp [held])
  have loc : s.sp+208 = cell os.profile a.b 208 := congrArg (fun w : Address => w+208) h.sp
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst624 s
  have r0 := at_inst624 e h.frame h.live h.pc al (Framed.read e h.frame _ _ (by
    rw [loc];exact .inr (.inr (.inr (.inr (g.frameRead (d := 208) (by cases os <;> decide) (by decide)))))))
  change Path engine os.profile a.b [⟨a.b.entry+624,4,[(.read,s.sp+208,8)]⟩] s u1 at r0
  rw [loc] at r0
  have ptr : reg u1 10 = a.b.result := by
    change s.mem.read64 (s.sp+208) = _
    rw [loc,read_word _ _ (g.frameFit (d := 208) (by cases os <;> decide))]
    exact bank
  have high : reg u1 10+0+8 = a.b.result+8 := by rw [ptr];simp
  have p1 : u1.pc = a.b.entry+628 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  let u2 := inst628 u1
  have r1 := at_inst628 (s := u1) e h.frame h.live p1
    (Framed.write (s := u1) e h.frame _ _ (by rw [ptr];exact g.outputWrite))
    (Framed.write (s := u1) e h.frame _ _ (by rw [high];exact g.outputWriteHigh))
  change Path engine os.profile a.b [⟨a.b.entry+628,4,[(.write,reg u1 10,16)]⟩] u1 u2 at r1
  rw [ptr] at r1
  let mid := {u1 with mem := u1.mem.write64 a.b.result next}
  obtain ⟨fm,w1⟩ := store_at (s := u1) (t := mid) (w := next) e h.frame g.outputWrite rfl
  obtain ⟨f2,w2⟩ := store_at (s := mid) (t := u2) (w := err) e fm g.outputWriteHigh
    (by dsimp only [mid];rw [← high,← ptr,← lo,← hi];rfl)
  have p2 : u2.pc = a.b.entry+632 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst632 u2
  have r2 := at_inst632 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+632,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+636 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have out : bytes u3.mem = finishBytes a.b (bytes s.mem) next err := by
    rw [w1] at w2;exact w2
  have ready : Ready a u3 := ⟨f2,h.live,p3,by simpa using h.sp,h.ambient,h.kept e out⟩
  have path : Path engine os.profile a.b (resultLog os a.b) s u3 :=
    r0.append (r1.append r2)
  obtain ⟨t,tail,restored,status,same⟩ := epilogue e ready c (status := 0) rfl
  rw [List.map_append]
  exact ⟨t,(Route.block path (resultScope e)).append tail,restored,status,by rw [same];exact out⟩

end Quic.FrameAck.ARM64
