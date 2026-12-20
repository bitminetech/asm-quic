import Proofs.QuicOnClientHelloX86FinishSites
import Proofs.QuicOnClientHelloSessionWrite
import Proofs.QuicOnClientHelloX86ReaderExit

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def selectionLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2439,4,[(.write,b.tls+8,8)]⟩,
   ⟨b.entry+2443,5,[(.read,cell p b 8,8)]⟩,
   ⟨b.entry+2448,7,[(.write,b.tls+632,8)]⟩,
   ⟨b.entry+2455,7,[(.write,b.tls+640,8)]⟩,
   ⟨b.entry+2462,2,[]⟩]

theorem selectionScope (e : Loaded l a) : Scoped os.profile a.b (selectionLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2439)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.tls+8,8))
      (g.writeSession (d := 8) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 2443)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 8,8))
      (show reads os.profile a.b (cell os.profile a.b 8) 8 from .inr (.inr (.inl (g.frameRead (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 2448)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.tls+632,8))
      (g.writeSession (d := 632) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 2455)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.tls+640,8))
      (g.writeSession (d := 640) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 2462)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem publishSelection {choice : Selection} (e : Loaded l a)
    (c : Children Cpu) (f : ExitAt a s 2439) (h : Carried a s choice)
    (status : s.regs.rax = 0) :
    ∃ t, Route engine os.profile a.b c ((selectionLog os.profile a.b).map Observation.step) s t ∧
      Ready a t ∧ t.regs.rax = 0 ∧
      bytes t.mem = selectedBytes a.b (bytes s.mem) choice := by
  have g := e.geometry
  have p0 := f.pc
  let u := inst2439 s
  have r0 := at_inst2439 (s := s) e f.frame f.live p0
  have p1 : u.rip = a.b.entry+2443 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨f1,m0⟩ := store_at (s := s) (t := u) (w := groupWord choice) e f.frame
    (g.writeSession (d := 8) (by decide)) (by rw [← h.tls,← h.group];rfl)
  let v := inst2443 u
  have r1 := at_inst2443 (s := u) e f1 f.live p1
  have p2 : v.rip = a.b.entry+2448 := by
    change u.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have key : v.regs.rcx = keyWord a.b choice := by
    change u.mem.readSize .q (s.regs.rsp+8) = _
    rw [f.sp]
    change u.mem.readSize .q (cell os.profile a.b 8) = _
    rw [read_word _ _ (g.frameFit (d := 8) (by cases os <;> decide))]
    change wordAt (bytes u.mem) (cell os.profile a.b 8) = _
    rw [m0,sessionWordKept g (i := 8) (by cases os <;> decide)
      (fun _ => sessionMiss g (d := 8) (by decide) (groupWord choice) (bytes s.mem)),h.key]
  have m1 : bytes v.mem = bytes u.mem := rfl
  let w := inst2448 v
  have r2 := at_inst2448 (s := v) e f1 f.live p2
  have p3 : w.rip = a.b.entry+2455 := by
    change v.rip+7 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨f3,m2⟩ := store_at (s := v) (t := w) (w := keyWord a.b choice) e f1
    (g.writeSession (d := 632) (by decide)) (by rw [← h.tls,← key];rfl)
  let z := inst2455 w
  have r3 := at_inst2455 (s := w) e f3 f.live p3
  have p4 : z.rip = a.b.entry+2462 := by
    change w.rip+7 = _
    rw [p3,BitVec.add_assoc];rfl
  obtain ⟨f4,m3⟩ := store_at (s := w) (t := z) (w := lengthWord choice) e f3
    (g.writeSession (d := 640) (by decide)) (by rw [← h.tls,← h.length];rfl)
  let t := inst2462 z
  have r4 := at_inst2462 (s := z) e f4 f.live p4
  have mem : bytes z.mem = selectedBytes a.b (bytes s.mem) choice := by
    rw [m3,m2,m1,m0];rfl
  have bank := f.bank.selected (g := g) (eq := mem) (by
    intro i v mem
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
      cases os <;> decide)
  have path : Path engine os.profile a.b (selectionLog os.profile a.b) s t := by
    simpa [selectionLog,observe,Ea.addr,Ea.offset,Regs.get,Cpu.getReg,p0,p1,p2,p3,p4,
      show s.regs.rbp = a.b.tls from h.tls,show v.regs.rbp = a.b.tls from h.tls,show w.regs.rbp = a.b.tls from h.tls,show u.regs.rsp = a.b.fp os.profile from f.sp,cell] using r0.append (r1.append (r2.append (r3.append (r4))))
  have target : z.rip + 2 + 47 = a.b.entry + 2511 := by
    rw [p4];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+2511) = true := (e.executable _ (g.site (d := 2511) (by rw [size os];decide))).2
  change Path _ _ _ _ s (inst2462 z) at path
  rw [inst2462,target,Cpu.setRipChecked,if_pos canon] at path
  exact ⟨_,.block path (selectionScope e),⟨f4,f.live,rfl,f.sp,f.ambient,bank⟩,status,mem⟩

end Quic.OnClientHello.X86_64
