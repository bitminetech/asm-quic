import Proofs.QuicOnClientHelloX86SuiteCompare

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

open Quic.OnEE (word_read)

variable {cur last mask : Address} {xs ys : Wire}

def markLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+512,5,[(.read,cell p b 0,8),(.write,cell p b 0,8)]⟩,
   ⟨b.entry+517,5,[]⟩]

theorem markScope (e : Loaded l a) : Scoped os.profile a.b (markLog os.profile a.b) := by
  have g := e.geometry
  have w (d : Nat) (small : d ≤ 24) : writes os.profile a.b (cell os.profile a.b d) 8 := by
    have room : 32 ≤ frame os.profile := by cases os <;> decide
    exact .inr (.inl (g.frameWord (off := d) (by omega) (by decide)))
  refine Scoped.cons (g.observed (d := 512) (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact (show reads os.profile a.b (cell os.profile a.b 0) 8 from
        .inr (.inr (.inl (g.frameRead (d := 0) (by cases os <;> decide) (by decide)))))
    · exact w 0 (by decide)
  refine Scoped.cons (g.observed (d := 517) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem markSuite (e : Loaded l a) (c : Children Cpu)
    (h : SuiteAt a s cur last xs ys mask 512) :
    ∃ t, Route engine os.profile a.b c ((markLog os.profile a.b).map Observation.step) s t ∧
      SuiteAt a t cur last xs ys (mask ||| 2) 378 := by
  have f := h.exit
  have p0 := f.pc
  let u := inst512 s
  have g := e.geometry
  have fit : 0 + 8 ≤ frame os.profile := by cases os <;> decide
  have can : writes os.profile a.b (cell os.profile a.b 0) 8 :=
    .inr (.inl (g.frameWord (off := 0) fit (by decide)))
  have r0 := at_inst512 (s := s) e f.frame f.live p0
  have p1 : u.rip = a.b.entry + 517 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have addr : s.regs.rsp = cell os.profile a.b 0 := by simp [f.sp,cell]
  have old : s.mem.readSize .q s.regs.rsp = mask := by
    rw [addr,read_word _ _ (g.frameFit (d := 0) fit),h.flags]
  obtain ⟨fr,mem⟩ := store_at (s := s) (t := u) (w := (mask ||| 2))
    e f.frame can (by rw [← addr,← old];rfl)
  have r1 := at_inst517 (s := u) e fr f.live p1
  have path : Path engine os.profile a.b (markLog os.profile a.b) s (inst517 u) := by
    unfold markLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1] using r0.append r1
  have run := Route.block (c := c) path (markScope e)
  have target : u.rip+5+(-144) = a.b.entry+378 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+378) = true :=
    (e.executable _ (g.site (d := 378) (by rw [size os];decide))).2
  rw [inst517,target,Cpu.setRipChecked,if_pos canon] at run
  have edit := Edit.word g fit mem
  have stay := edit.outside g fit
  have span := h.window.span.preserved g (t := bytes u.mem) (fun v ok _ => stay v ok)
  refine ⟨_,run,⟨fr,f.live,rfl,f.sp,f.ambient,keptLocal g edit (by decide) f.bank⟩,
    fun v ok => (stay v ok).trans (h.outside v ok),⟨span,h.window.extent⟩,
    h.conn,h.limit,h.work,h.tls,h.base,?_,?_,?_,h.direction,h.cursor,h.bound,?_⟩
  · change wordAt (bytes u.mem) _ = _
    rw [edit.atWord g (by cases os <;> decide) (by decide),h.key]
  · change wordAt (bytes u.mem) _ = _
    rw [edit.atWord g (by cases os <;> decide) (by decide),h.group]
  · change wordAt (bytes u.mem) _ = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  · change wordAt (bytes u.mem) _ = _
    rw [edit.atWord g (by cases os <;> decide) (by decide),h.savedEnd]

end Quic.OnClientHello.X86_64
