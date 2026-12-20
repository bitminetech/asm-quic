import Proofs.QuicOnClientHelloX86MatchFlagSites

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
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

def signatureMarkLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2192,5,[(.read,cell p b 0,8),(.write,cell p b 0,8)]⟩,
   ⟨b.entry+2197,5,[]⟩]

theorem signatureMarkScope (e : Loaded l a) : Scoped os.profile a.b (signatureMarkLog os.profile a.b) := by
  have g := e.geometry
  have w (d : Nat) (small : d ≤ 24) : writes os.profile a.b (cell os.profile a.b d) 8 := by
    have room : 32 ≤ frame os.profile := by cases os <;> decide
    exact .inr (.inl (g.frameWord (off := d) (by omega) (by decide)))
  refine Scoped.cons (g.observed (d := 2192) (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact (show reads os.profile a.b (cell os.profile a.b 0) 8 from
        .inr (.inr (.inl (g.frameRead (d := 0) (by cases os <;> decide) (by decide)))))
    · exact w 0 (by decide)
  refine Scoped.cons (g.observed (d := 2197) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem signatureMark (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 2192 cur xs q mark) :
    ∃ t, Route engine os.profile a.b c ((signatureMarkLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t 823 cur xs (Matcher.set q .signature) mark := by
  have v := h.scan
  have f := v.exit
  have p0 := f.pc
  let u := inst2192 s
  have g := e.geometry
  have fit : 0 + 8 ≤ frame os.profile := by cases os <;> decide
  have can : writes os.profile a.b (cell os.profile a.b 0) 8 :=
    .inr (.inl (g.frameWord (off := 0) fit (by decide)))
  have r0 := at_inst2192 (s := s) e f.frame f.live p0
  have p1 : u.rip = a.b.entry + 2197 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have addr : s.regs.rsp = cell os.profile a.b 0 := by simp [f.sp,cell]
  have old : s.mem.readSize .q s.regs.rsp = indicators q := by
    rw [addr,read_word _ _ (g.frameFit (d := 0) fit),v.flags]
  obtain ⟨fr,mem⟩ := store_at (s := s) (t := u) (w := (indicators q ||| 4))
    e f.frame can (by rw [← addr,← old];rfl)
  have r1 := at_inst2197 (s := u) e fr f.live p1
  have path : Path engine os.profile a.b (signatureMarkLog os.profile a.b) s (inst2197 u) := by
    unfold signatureMarkLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1] using r0.append r1
  have run := Route.block (c := c) path (signatureMarkScope e)
  have target : u.rip+5+(-1379) = a.b.entry+823 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+823) = true :=
    (e.executable _ (g.site (d := 823) (by rw [size os];decide))).2
  rw [inst2197,target,Cpu.setRipChecked,if_pos canon] at run
  have edit := Edit.word g fit mem
  have keep : Unpublished os.profile a.b (bytes s.mem) (bytes u.mem) :=
    fun a ok _ => edit.outside g fit a ok
  have live : ScanAt a u 2197 (Matcher.set q .signature) mark := by
    refine ⟨⟨fr,f.live,p1,f.sp,f.ambient,keptLocal g edit (by decide) f.bank⟩,v.outside.trans keep,
      v.deferred.preserved g keep,v.conn,v.limit,v.work,v.tls,v.base,?_,?_,?_,v.direction,?_⟩
    · rw [edit.atWord g (by cases os <;> decide) (by decide)]
      exact v.key
    · rw [edit.atWord g (by cases os <;> decide) (by decide)]
      exact v.group
    · rw [mem,Quic.StreamFree.Registered.wordWritten,Matcher.flags .signature q];rfl
    · intro data eq
      rw [edit.atWord g (k := 80) (by cases os <;> decide) (by decide),
          edit.atWord g (k := 88) (by cases os <;> decide) (by decide)]
      exact v.params _ eq
  refine ⟨_,run,?_,h.input.preserved g keep,h.cursor⟩
  exact ⟨⟨fr,f.live,rfl,f.sp,f.ambient,live.exit.bank⟩,live.outside,live.deferred,live.conn,
    live.limit,live.work,live.tls,live.base,live.key,live.group,live.flags,live.direction,live.params⟩

def alpnMarkLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2272,5,[(.read,cell p b 0,8),(.write,cell p b 0,8)]⟩,
   ⟨b.entry+2277,5,[]⟩]

theorem alpnMarkScope (e : Loaded l a) : Scoped os.profile a.b (alpnMarkLog os.profile a.b) := by
  have g := e.geometry
  have w (d : Nat) (small : d ≤ 24) : writes os.profile a.b (cell os.profile a.b d) 8 := by
    have room : 32 ≤ frame os.profile := by cases os <;> decide
    exact .inr (.inl (g.frameWord (off := d) (by omega) (by decide)))
  refine Scoped.cons (g.observed (d := 2272) (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact (show reads os.profile a.b (cell os.profile a.b 0) 8 from
        .inr (.inr (.inl (g.frameRead (d := 0) (by cases os <;> decide) (by decide)))))
    · exact w 0 (by decide)
  refine Scoped.cons (g.observed (d := 2277) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem alpnMark (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 2272 cur xs q mark) :
    ∃ t, Route engine os.profile a.b c ((alpnMarkLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t 823 cur xs (Matcher.set q .alpn) mark := by
  have v := h.scan
  have f := v.exit
  have p0 := f.pc
  let u := inst2272 s
  have g := e.geometry
  have fit : 0 + 8 ≤ frame os.profile := by cases os <;> decide
  have can : writes os.profile a.b (cell os.profile a.b 0) 8 :=
    .inr (.inl (g.frameWord (off := 0) fit (by decide)))
  have r0 := at_inst2272 (s := s) e f.frame f.live p0
  have p1 : u.rip = a.b.entry + 2277 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have addr : s.regs.rsp = cell os.profile a.b 0 := by simp [f.sp,cell]
  have old : s.mem.readSize .q s.regs.rsp = indicators q := by
    rw [addr,read_word _ _ (g.frameFit (d := 0) fit),v.flags]
  obtain ⟨fr,mem⟩ := store_at (s := s) (t := u) (w := (indicators q ||| 8))
    e f.frame can (by rw [← addr,← old];rfl)
  have r1 := at_inst2277 (s := u) e fr f.live p1
  have path : Path engine os.profile a.b (alpnMarkLog os.profile a.b) s (inst2277 u) := by
    unfold alpnMarkLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1] using r0.append r1
  have run := Route.block (c := c) path (alpnMarkScope e)
  have target : u.rip+5+(-1459) = a.b.entry+823 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+823) = true :=
    (e.executable _ (g.site (d := 823) (by rw [size os];decide))).2
  rw [inst2277,target,Cpu.setRipChecked,if_pos canon] at run
  have edit := Edit.word g fit mem
  have keep : Unpublished os.profile a.b (bytes s.mem) (bytes u.mem) :=
    fun a ok _ => edit.outside g fit a ok
  have live : ScanAt a u 2277 (Matcher.set q .alpn) mark := by
    refine ⟨⟨fr,f.live,p1,f.sp,f.ambient,keptLocal g edit (by decide) f.bank⟩,v.outside.trans keep,
      v.deferred.preserved g keep,v.conn,v.limit,v.work,v.tls,v.base,?_,?_,?_,v.direction,?_⟩
    · rw [edit.atWord g (by cases os <;> decide) (by decide)]
      exact v.key
    · rw [edit.atWord g (by cases os <;> decide) (by decide)]
      exact v.group
    · rw [mem,Quic.StreamFree.Registered.wordWritten,Matcher.flags .alpn q];rfl
    · intro data eq
      rw [edit.atWord g (k := 80) (by cases os <;> decide) (by decide),
          edit.atWord g (k := 88) (by cases os <;> decide) (by decide)]
      exact v.params _ eq
  refine ⟨_,run,?_,h.input.preserved g keep,h.cursor⟩
  exact ⟨⟨fr,f.live,rfl,f.sp,f.ambient,live.exit.bank⟩,live.outside,live.deferred,live.conn,
    live.limit,live.work,live.tls,live.base,live.key,live.group,live.flags,live.direction,live.params⟩

end Quic.OnClientHello.X86_64
