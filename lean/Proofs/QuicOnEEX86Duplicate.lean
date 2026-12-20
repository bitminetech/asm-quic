import Proofs.QuicOnEEX86MarkSites

namespace Quic.OnEE.X86_64
open X86
open Quic.Baseline Quic.OnEE.Registered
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
variable {q : Pending} {mark cur : Address} {payload xs : Wire}

def duplicateLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+493,4,[(.read,b.fp p,1)]⟩,
   ⟨b.entry+497,2,[]⟩]

theorem duplicateScope (e : Loaded l a) : Scoped os.profile a.b (duplicateLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 493)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.fp os.profile,1))
      (show reads os.profile a.b (a.b.fp os.profile) 1 from
        .inr (.inr (.inl (by
          have eq : a.b.fp os.profile = cell os.profile a.b 0 := by simp [cell]
          rw [eq]
          exact g.frameRead (d := 0) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 497)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure MarkAt (a : Invocation os) (s : Cpu) (off : Nat) (cur : Address) (payload xs : Wire)
    (q : Pending) (mark : Address) : Prop where
  loop : LoopAt a s off (endOf cur payload) xs q mark
  input : Span a.b (bytes s.mem) cur (payload ++ xs)
  start : s.regs.rax = cur
  last : s.regs.rcx = endOf cur payload

theorem duplicate (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 493 cur payload xs q mark 57) :
    ∃ t, Route engine os.profile a.b c ((duplicateLog os.profile a.b).map Observation.step) s t ∧
      MarkAt a t (if q.params.isSome then 548 else 499) cur payload xs q mark := by
  have g := h.loop.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 493 := f.pc
  have r0 := at_inst493 e f.frame f.live p0
  let u := inst493 s
  have p1 : u.rip = a.b.entry + 497 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst497 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (duplicateLog os.profile a.b) s (inst497 u) := by
    simpa [observe,duplicateLog,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1,f.sp] using r0.append r1
  have flag : Cc.ne.eval u.flags = q.params.isSome := by
    change Cc.ne.eval (Flags.logic .b (s.mem.readSize .b s.regs.rsp &&& 2) s.undefBit.1 s.flags) = _
    rw [g.byteFlags e]
    unfold indicators
    cases q.negotiated <;> cases q.params.isSome <;> rfl
  have run := Route.block (c := c) path (duplicateScope e)
  rw [inst497,flag] at run
  cases eq : q.params.isSome
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 2 = a.b.entry + 499 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.direction,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last⟩
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 2 + 49 = a.b.entry + 548 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+548) = true :=
      (e.executable _ (e.geometry.site (d := 548) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.direction,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last⟩

end Quic.OnEE.X86_64
