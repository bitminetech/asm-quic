import Proofs.QuicOnClientHelloARM64FinishSites
import Proofs.QuicOnClientHelloSessionWrite
import Proofs.QuicOnClientHelloARM64ReaderExit

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
open Arm64
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def selectionLog (b : Buffers) : List Event :=
  [⟨b.entry+1956,4,[(.write,b.tls+8,8)]⟩,
   ⟨b.entry+1960,4,[(.write,b.tls+632,8)]⟩,
   ⟨b.entry+1964,4,[(.write,b.tls+640,8)]⟩,
   ⟨b.entry+1968,4,[]⟩]

theorem selectionScope (e : Loaded l a) : Scoped os.profile a.b (selectionLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1956)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.tls+8,8))
      (g.writeSession (d := 8) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 1960)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.tls+632,8))
      (g.writeSession (d := 632) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 1964)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.tls+640,8))
      (g.writeSession (d := 640) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 1968)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem publishSelection {choice : Selection} (e : Loaded l a)
    (c : Children Arm64.State) (f : ExitAt a s 1956) (h : Carried a s choice)
    (status : reg s 0 = 0) :
    ∃ t, Route engine os.profile a.b c ((selectionLog a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 0 ∧
      bytes t.mem = selectedBytes a.b (bytes s.mem) choice := by
  have g := e.geometry
  have p0 := f.pc
  let u := inst1956 s
  have r0 := at_inst1956 (s := s) e f.frame f.live p0
    (Framed.write e f.frame _ _ (by rw [show reg s 20 = a.b.tls from h.tls];exact g.writeSession (d := 8) (by decide)))
  have p1 : u.pc = a.b.entry+1960 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨f1,m0⟩ := store_at (s := s) (t := u) (w := groupWord choice) e f.frame
    (g.writeSession (d := 8) (by decide)) (by rw [← h.tls,← h.group];rfl)
  let v := inst1960 u
  have r1 := at_inst1960 (s := u) e f1 f.live p1
    (Framed.write e f1 _ _ (by rw [show reg u 20 = a.b.tls from h.tls];exact g.writeSession (d := 632) (by decide)))
  have p2 : v.pc = a.b.entry+1964 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨f2,m1⟩ := store_at (s := u) (t := v) (w := keyWord a.b choice) e f1
    (g.writeSession (d := 632) (by decide)) (by rw [← h.tls,← h.key];rfl)
  let w := inst1964 v
  have r2 := at_inst1964 (s := v) e f2 f.live p2
    (Framed.write e f2 _ _ (by rw [show reg v 20 = a.b.tls from h.tls];exact g.writeSession (d := 640) (by decide)))
  have p3 : w.pc = a.b.entry+1968 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨f3,m2⟩ := store_at (s := v) (t := w) (w := lengthWord choice) e f2
    (g.writeSession (d := 640) (by decide)) (by rw [← h.tls,← h.length];rfl)
  let z := inst1968 w
  have r3 := at_inst1968 (s := w) e f3 f.live p3
  have mem : bytes w.mem = selectedBytes a.b (bytes s.mem) choice := by
    rw [m2,m1,m0];rfl
  have bank := f.bank.selected (g := g) (eq := mem) (by
    intro i v mem
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
      cases os <;> decide)
  have path : Path engine os.profile a.b (selectionLog a.b) s z := by
    have eq0 : observe a.b.entry 489 s = ⟨a.b.entry+1956,4,[(.write,a.b.tls+8,8)]⟩ := by
      rw [← h.tls];rfl
    have eq1 : observe a.b.entry 490 u = ⟨a.b.entry+1960,4,[(.write,a.b.tls+632,8)]⟩ := by
      rw [← h.tls];rfl
    have eq2 : observe a.b.entry 491 v = ⟨a.b.entry+1964,4,[(.write,a.b.tls+640,8)]⟩ := by
      rw [← h.tls];rfl
    rw [eq0] at r0
    rw [eq1] at r1
    rw [eq2] at r2
    exact r0.append (r1.append (r2.append (r3)))
  have pc : z.pc = a.b.entry+2024 := by
    change w.pc+56 = _
    rw [p3,BitVec.add_assoc];rfl
  exact ⟨_,.block path (selectionScope e),⟨f3,f.live,pc,f.sp,f.ambient,bank⟩,status,mem⟩

end Quic.OnClientHello.ARM64
