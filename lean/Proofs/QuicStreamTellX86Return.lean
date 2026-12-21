import Proofs.QuicStreamTellX86CommitSites
import Proofs.QuicStreamTellOutput

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Quic.StreamFree.Registered (written wordAt)

def publishLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1127,4,[(.read,cell p b 0,8)]⟩,
   ⟨b.entry+1131,3,[(.write,b.freed,8)]⟩,
   ⟨b.entry+1134,2,[]⟩]

theorem publishScope (e : Loaded l a) : Scoped os.profile a.b (publishLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1127)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 0,8)) (show reads os.profile a.b (cell os.profile a.b 0) 8 from .inr (.inr (.inr (g.frameRead (d := 0) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 1131)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.freed,8)) (g.outputWrite))) ?_
  refine Scoped.cons (g.observed (d := 1134)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure AtReturn (a : Invocation os) (s : Cpu) (w : Address) : Prop where
  frame : Framed a s
  live : s.ms = none
  pc : s.rip = a.b.entry + 1127
  sp : s.regs.rsp = a.b.fp os.profile
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  dest : wordAt (bytes s.mem) (cell os.profile a.b 0) = a.b.freed
  value : s.regs.rax = w
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

theorem throughReturn {s : Cpu} {w : Address} (e : Loaded l a)
    (h : AtReturn a s w) (rest : Children Cpu) :
    ∃ t, Route engine os.profile a.b rest
        (((publishLog os.profile a.b) ++ restoreLog os.profile a.b).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = 0 ∧ bytes t.mem = written (bytes s.mem) a.b.freed w := by
  have g := e.geometry
  have savedAfter := h.bank.publish g w (by
    intro i x hi
    simp [saved] at hi
    have fs : frame os.profile = 152 := by cases os <;> rfl
    rw [fs]
    rcases hi with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide)
  let u := inst1127 s
  have r0 := at_inst1127 e h.frame h.live h.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rsp,8)]⟩] s u at r0
  have address : s.regs.rsp = cell os.profile a.b 0 := by simp [h.sp,cell]
  rw [h.pc,address] at r0
  have dest : u.regs.rcx = a.b.freed := by
    change s.mem.readSize .q s.regs.rsp = _
    rw [address,read_word _ _ (g.frameFit (d := 0) (by cases os <;> decide))]
    exact h.dest
  have p1 : u.rip = a.b.entry + 1131 := by
    change s.rip + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  let v := inst1131 u
  have r1 := at_inst1131 (s := u) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u.rip,3,[(.write,u.regs.rcx,8)]⟩] u v at r1
  rw [p1,dest] at r1
  obtain ⟨f,m⟩ := store_at (s := u) (t := v) (w := w) e h.frame g.outputWrite
    (by rw [← dest,← h.value];rfl)
  have p2 : v.rip = a.b.entry + 1134 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let z := inst1134 v
  have r2 := at_inst1134 e f h.live p2
  change Path engine os.profile a.b [⟨v.rip,2,[]⟩] v z at r2
  rw [p2] at r2
  have path : Path engine os.profile a.b (publishLog os.profile a.b) s z :=
    r0.append (r1.append r2)
  have pc : z.rip = a.b.entry + 1136 := by
    change v.rip+2 = _
    rw [p2,BitVec.add_assoc];rfl
  have ready : Ready a z :=
    ⟨f,h.live,pc,h.sp,h.ambient,by change Saved _ _ (bytes v.mem) _;rw [m];exact savedAfter⟩
  have code : z.regs.rax = 0 := rfl
  obtain ⟨t,back,regs,out,mem⟩ := epilogue e ready rest code
  rw [List.map_append]
  refine ⟨t,.append (.block path (publishScope e)) back,regs,out,?_⟩
  rw [mem]
  exact m

end Quic.StreamTell.X86_64
