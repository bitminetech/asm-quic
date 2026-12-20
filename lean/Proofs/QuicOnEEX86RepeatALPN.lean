import Proofs.QuicOnEEX86NegotiationSites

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
variable {q : Pending} {mark cur : Address} {xs : Wire}

def repeatALPNLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+465,4,[(.read,b.fp p,1)]⟩,
   ⟨b.entry+469,2,[]⟩]

theorem repeatALPNScope (e : Loaded l a) : Scoped os.profile a.b (repeatALPNLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 465)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.fp os.profile,1))
      (show reads os.profile a.b (a.b.fp os.profile) 1 from
        .inr (.inr (.inl (by
          have eq : a.b.fp os.profile = cell os.profile a.b 0 := by simp [cell]
          rw [eq]
          exact g.frameRead (d := 0) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 469)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem repeatALPN (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 465 cur xs q mark) :
    ∃ t, Route engine os.profile a.b c ((repeatALPNLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if q.negotiated then 548 else 471) cur xs q mark := by
  have g := h.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 465 := f.pc
  have r0 := at_inst465 e f.frame f.live p0
  let u := inst465 s
  have p1 : u.rip = a.b.entry + 469 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst469 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (repeatALPNLog os.profile a.b) s (inst469 u) := by
    simpa [observe,repeatALPNLog,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1,f.sp] using r0.append r1
  have flag : Cc.ne.eval u.flags = q.negotiated := by
    change Cc.ne.eval (Flags.logic .b (s.mem.readSize .b s.regs.rsp &&& 1) s.undefBit.1 s.flags) = _
    rw [g.byteFlags e]
    unfold indicators
    cases q.negotiated <;> cases q.params.isSome <;> rfl
  have run := Route.block (c := c) path (repeatALPNScope e)
  rw [inst469,flag] at run
  cases eq : q.negotiated
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 2 = a.b.entry + 471 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.direction,g.params⟩,h.input,h.cursor⟩⟩
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 2 + 77 = a.b.entry + 548 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+548) = true :=
      (e.executable _ (e.geometry.site (d := 548) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.direction,g.params⟩,h.input,h.cursor⟩⟩

end Quic.OnEE.X86_64
