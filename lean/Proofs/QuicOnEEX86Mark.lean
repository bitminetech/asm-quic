import Proofs.QuicOnEERemember
import Proofs.QuicOnEEX86Duplicate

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

def markLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+499,5,[(.write,cell p b 16,8)]⟩,
   ⟨b.entry+504,5,[(.write,cell p b 24,8)]⟩,
   ⟨b.entry+509,5,[(.read,cell p b 0,8),(.write,cell p b 0,8)]⟩,
   ⟨b.entry+514,5,[]⟩]

theorem markScope (e : Loaded l a) : Scoped os.profile a.b (markLog os.profile a.b) := by
  have g := e.geometry
  have w (d : Nat) (small : d ≤ 24) : writes os.profile a.b (cell os.profile a.b d) 8 := by
    have room : 32 ≤ frame os.profile := by cases os <;> decide
    exact .inr (.inl (g.frameWord (off := d) (by omega) (by decide)))
  refine Scoped.cons (g.observed (d := 499) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 16,8)) (w _ (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 504) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 24,8)) (w _ (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 509) (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact (show reads os.profile a.b (cell os.profile a.b 0) 8 from
        .inr (.inr (.inl (g.frameRead (d := 0) (by cases os <;> decide) (by decide)))))
    · exact w 0 (by decide)
  refine Scoped.cons (g.observed (d := 514) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem saveParameters (e : Loaded l a) (c : Children Cpu)
    (h : MarkAt a s 499 cur payload xs q mark) (fresh : q.params = none) :
    ∃ t, Route engine os.profile a.b c ((markLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t 145 (endOf cur payload) xs (remember q payload) cur := by
  have g := h.loop.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 499 := f.pc
  have geo := e.geometry
  have room : 32 ≤ frame os.profile := by cases os <;> decide
  have can (d : Nat) (fit : d ≤ 24) : writes os.profile a.b (cell os.profile a.b d) 8 :=
    .inr (.inl (geo.frameWord (off := d) (by omega) (by decide)))
  let u1 := inst499 s
  have r0 := at_inst499 (s := s) e f.frame f.live p0
  have p1 : u1.rip = a.b.entry + 504 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have addr0 : s.regs.rsp+16 = cell os.profile a.b 16 := by rw [f.sp];rfl
  obtain ⟨fr1,store1⟩ := store_at (s := s) (t := u1) (w := cur)
    e f.frame (can 16 (by decide))
    (by rw [← addr0,← h.start];rfl)
  let u2 := inst504 u1
  have r1 := at_inst504 (s := u1) e fr1 f.live p1
  have p2 : u2.rip = a.b.entry + 509 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have addr1 : s.regs.rsp+24 = cell os.profile a.b 24 := by rw [f.sp];rfl
  obtain ⟨fr2,store2⟩ := store_at (s := u1) (t := u2) (w := (endOf cur payload))
    e fr1 (can 24 (by decide))
    (by rw [← addr1,← h.last];rfl)
  let u3 := inst509 u2
  have r2 := at_inst509 (s := u2) e fr2 f.live p2
  have p3 : u3.rip = a.b.entry + 514 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have addr2 : s.regs.rsp = cell os.profile a.b 0 := by simp [f.sp,cell]
  have old : u2.mem.readSize .q s.regs.rsp = indicators q := by
    have lo := Edit.word (i := 16) geo (by omega) store1
    have hi := Edit.word (i := 24) geo (by omega) store2
    rw [addr2,read_word _ _ (geo.frameFit (d := 0) (by omega)),
      hi.atWord geo (by omega) (by decide),lo.atWord geo (by omega) (by decide),g.flags]
  obtain ⟨fr3,store3⟩ := store_at (s := u2) (t := u3) (w := (indicators q ||| 2))
    e fr2 (can 0 (by decide))
    (by rw [← addr2,← old];rfl)
  let u4 := inst514 u3
  have r3 := at_inst514 (s := u3) e fr3 f.live p3
  have path : Path engine os.profile a.b (markLog os.profile a.b) s u4 := by
    unfold markLog
    rw [← addr0,← addr1,← addr2]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1,p2,p3] using
      r0.append (r1.append (r2.append r3))
  have run := Route.block (c := c) path (markScope e)
  have target : u3.rip+5+(-374) = a.b.entry+145 := by
    rw [p3];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+145) = true :=
    (e.executable _ (geo.site (d := 145) (by rw [size os];decide))).2
  unfold u4 inst514 at run
  rw [target,Cpu.setRipChecked,if_pos canon] at run
  obtain ⟨change,flags,lo,hi⟩ := rememberSlots (payload := payload) geo room fresh store1 store2 store3
  have keep : Unpublished os.profile a.b (bytes s.mem) (bytes u3.mem) :=
    fun v ok _ => change.outside geo room v ok
  refine ⟨_,run,⟨⟨fr3,f.live,rfl,f.sp,f.ambient,keepSaved geo f.bank change (by decide)⟩,
    g.outside.trans keep,?_,g.conn,g.limit,g.work,flags,g.direction,?_⟩,
    h.loop.input.preserved geo keep,h.loop.cursor⟩
  · exact rememberDeferred (h.input.preserved geo keep)
  · intro data eq
    change some payload = some data at eq
    cases eq
    exact ⟨lo,hi⟩

end Quic.OnEE.X86_64
