import Proofs.QuicOnEEX86RepeatALPN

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

def approveLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+471,5,[(.read,cell p b 0,8),(.write,cell p b 0,8)]⟩,
   ⟨b.entry+476,5,[]⟩]

theorem approveScope (e : Loaded l a) : Scoped os.profile a.b (approveLog os.profile a.b) := by
  have g := e.geometry
  have w (d : Nat) (small : d ≤ 24) : writes os.profile a.b (cell os.profile a.b d) 8 := by
    have room : 32 ≤ frame os.profile := by cases os <;> decide
    exact .inr (.inl (g.frameWord (off := d) (by omega) (by decide)))
  refine Scoped.cons (g.observed (d := 471) (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact (show reads os.profile a.b (cell os.profile a.b 0) 8 from
        .inr (.inr (.inl (g.frameRead (d := 0) (by cases os <;> decide) (by decide)))))
    · exact w 0 (by decide)
  refine Scoped.cons (g.observed (d := 476) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem approve (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 471 cur xs q mark) (fresh : q.negotiated = false) :
    ∃ t, Route engine os.profile a.b c ((approveLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t 145 cur xs {q with negotiated := true} mark := by
  have g := h.scan
  have f := g.exit
  have flag : indicators {q with negotiated := true} = indicators q ||| 1 := by
    simp only [indicators,fresh]
    cases q.params.isSome <;> decide
  have geo := e.geometry
  have room : 32 ≤ frame os.profile := by cases os <;> decide
  have pc : s.rip = a.b.entry+471 := f.pc
  have addr : s.regs.rsp = cell os.profile a.b 0 := by simp [f.sp,cell]
  have old : s.mem.readSize .q s.regs.rsp = indicators q := by
    rw [addr,read_word _ _ (geo.frameFit (d := 0) (by omega))]
    exact g.flags
  let u := inst471 s
  have r0 := at_inst471 e f.frame f.live pc
  have p1 : u.rip = a.b.entry+476 := by
    change s.rip+5 = _
    rw [pc,BitVec.add_assoc];rfl
  obtain ⟨fr,mem⟩ := store_at (s := s) (t := u) (x := cell os.profile a.b 0)
    (w := indicators q ||| 1) e f.frame (.inr (.inl (geo.frameWord (off := 0) (by omega) (by decide))))
    (by rw [← addr,← old];rfl)
  have r1 := at_inst476 (s := u) e fr f.live p1
  have path : Path engine os.profile a.b (approveLog os.profile a.b) s (inst476 u) := by
    unfold approveLog;rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,pc,p1] using r0.append r1
  have run := Route.block (c := c) path (approveScope e)
  have target : u.rip+5+(-336) = a.b.entry+145 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+145) = true :=
    (e.executable _ (geo.site (d := 145) (by rw [size os];decide))).2
  rw [inst476,target,Cpu.setRipChecked,if_pos canon] at run
  have change := Edit.word (i := 0) geo (by omega) mem
  have keep : Unpublished os.profile a.b (bytes s.mem) (bytes u.mem) :=
    fun v ok _ => change.outside geo (by omega) v ok
  have flags : wordAt (bytes u.mem) (cell os.profile a.b 0) = indicators {q with negotiated := true} := by
    rw [mem,Quic.StreamFree.Registered.wordWritten,flag]
  refine ⟨_,run,⟨⟨fr,f.live,rfl,f.sp,f.ambient,keepSaved geo f.bank change (by decide)⟩,
    g.outside.trans keep,g.deferred.preserved geo keep,g.conn,g.limit,g.work,flags,g.direction,?_⟩,
    h.input.preserved geo keep,h.cursor⟩
  intro data eq
  change wordAt (bytes u.mem) _ = _ ∧ wordAt (bytes u.mem) _ = _
  rw [change.atWord geo (by omega) (by decide),change.atWord geo (by omega) (by decide)]
  exact g.params _ eq

end Quic.OnEE.X86_64
