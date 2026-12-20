import Proofs.QuicOnClientHelloX86InnerCompare

namespace Quic.OnClientHello.X86_64.Inner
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

def versionMarkLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1371,5,[(.read,cell p b 0,8),(.write,cell p b 0,8)]⟩,
   ⟨b.entry+1376,5,[]⟩]

theorem versionMarkScope (e : Loaded l a) : Scoped os.profile a.b (versionMarkLog os.profile a.b) := by
  have g := e.geometry
  have w (d : Nat) (small : d ≤ 24) : writes os.profile a.b (cell os.profile a.b d) 8 := by
    have room : 32 ≤ frame os.profile := by cases os <;> decide
    exact .inr (.inl (g.frameWord (off := d) (by omega) (by decide)))
  refine Scoped.cons (g.observed (d := 1371) (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact (show reads os.profile a.b (cell os.profile a.b 0) 8 from
        .inr (.inr (.inl (g.frameRead (d := 0) (by cases os <;> decide) (by decide)))))
    · exact w 0 (by decide)
  refine Scoped.cons (g.observed (d := 1376) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem versionMark (e : Loaded l a) (c : Children Cpu)
    (h : ElementAt a s 1371 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((versionMarkLog os.profile a.b).map Observation.step) s t ∧
      ElementAt a t 1237 cur last xs ys {q with tls13 := true} mark n := by
  have v := h.val.scan
  have f := v.exit
  have p0 := f.pc
  let u := inst1371 s
  have g := e.geometry
  have fit : 0 + 8 ≤ frame os.profile := by cases os <;> decide
  have can : writes os.profile a.b (cell os.profile a.b 0) 8 :=
    .inr (.inl (g.frameWord (off := 0) fit (by decide)))
  have r0 := at_inst1371 (s := s) e f.frame f.live p0
  have p1 : u.rip = a.b.entry + 1376 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have addr : s.regs.rsp = cell os.profile a.b 0 := by simp [f.sp,cell]
  have old : s.mem.readSize .q s.regs.rsp = indicators q := by
    rw [addr,read_word _ _ (g.frameFit (d := 0) fit),v.flags]
  obtain ⟨fr,mem⟩ := store_at (s := s) (t := u) (w := (indicators q ||| 1))
    e f.frame can (by rw [← addr,← old];rfl)
  have r1 := at_inst1376 (s := u) e fr f.live p1
  have path : Path engine os.profile a.b (versionMarkLog os.profile a.b) s (inst1376 u) := by
    unfold versionMarkLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1] using r0.append r1
  have run := Route.block (c := c) path (versionMarkScope e)
  have target : u.rip+5+(-144) = a.b.entry+1237 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+1237) = true :=
    (e.executable _ (g.site (d := 1237) (by rw [size os];decide))).2
  rw [inst1376,target,Cpu.setRipChecked,if_pos canon] at run
  have edit := Edit.word g fit mem
  have keep : Unpublished os.profile a.b (bytes s.mem) (bytes u.mem) :=
    fun a ok _ => edit.outside g fit a ok
  have live : ScanAt a u 1376 {q with tls13 := true} mark := by
    refine ⟨⟨fr,f.live,p1,f.sp,f.ambient,keptLocal g edit (by decide) f.bank⟩,v.outside.trans keep,
      v.deferred.preserved g keep,v.conn,v.limit,v.work,v.tls,v.base,?_,?_,?_,v.direction,?_⟩
    · rw [edit.atWord g (by cases os <;> decide) (by decide)]
      exact v.key
    · rw [edit.atWord g (by cases os <;> decide) (by decide)]
      exact v.group
    · rw [mem,Quic.StreamFree.Registered.wordWritten,OfferList.versionFlag]
    · intro data eq
      rw [edit.atWord g (k := 80) (by cases os <;> decide) (by decide),
          edit.atWord g (k := 88) (by cases os <;> decide) (by decide)]
      exact v.params _ eq
  have saved : wordAt (bytes u.mem) (cell os.profile a.b 16) = last := by
    rw [edit.atWord g (by cases os <;> decide) (by decide),h.endPtr]
  refine ⟨_,run,⟨?_,⟨h.val.input.span.preserved g keep,h.val.input.extent⟩,h.val.next,h.val.value,
    h.val.bound,h.val.limit⟩,saved⟩
  exact ⟨⟨fr,f.live,rfl,f.sp,f.ambient,live.exit.bank⟩,live.outside,live.deferred,live.conn,
    live.limit,live.work,live.tls,live.base,live.key,live.group,live.flags,live.direction,live.params⟩

def firstGroupMarkLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1634,5,[(.read,cell p b 0,8),(.write,cell p b 0,8)]⟩]

theorem firstGroupMarkScope (e : Loaded l a) : Scoped os.profile a.b (firstGroupMarkLog os.profile a.b) := by
  have g := e.geometry
  have w (d : Nat) (small : d ≤ 24) : writes os.profile a.b (cell os.profile a.b d) 8 := by
    have room : 32 ≤ frame os.profile := by cases os <;> decide
    exact .inr (.inl (g.frameWord (off := d) (by omega) (by decide)))
  refine Scoped.cons (g.observed (d := 1634) (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact (show reads os.profile a.b (cell os.profile a.b 0) 8 from
        .inr (.inr (.inl (g.frameRead (d := 0) (by cases os <;> decide) (by decide)))))
    · exact w 0 (by decide)
  exact .empty

theorem firstGroupMark (e : Loaded l a) (c : Children Cpu)
    (h : ElementAt a s 1634 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((firstGroupMarkLog os.profile a.b).map Observation.step) s t ∧
      ElementAt a t 1639 cur last xs ys {q with x25519 := true} mark n := by
  have v := h.val.scan
  have f := v.exit
  have p0 := f.pc
  let u := inst1634 s
  have g := e.geometry
  have fit : 0 + 8 ≤ frame os.profile := by cases os <;> decide
  have can : writes os.profile a.b (cell os.profile a.b 0) 8 :=
    .inr (.inl (g.frameWord (off := 0) fit (by decide)))
  have r0 := at_inst1634 (s := s) e f.frame f.live p0
  have p1 : u.rip = a.b.entry + 1639 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have addr : s.regs.rsp = cell os.profile a.b 0 := by simp [f.sp,cell]
  have old : s.mem.readSize .q s.regs.rsp = indicators q := by
    rw [addr,read_word _ _ (g.frameFit (d := 0) fit),v.flags]
  obtain ⟨fr,mem⟩ := store_at (s := s) (t := u) (w := (indicators q ||| 32))
    e f.frame can (by rw [← addr,← old];rfl)
  have path : Path engine os.profile a.b (firstGroupMarkLog os.profile a.b) s u := by
    unfold firstGroupMarkLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0] using r0
  have run := Route.block (c := c) path (firstGroupMarkScope e)
  have edit := Edit.word g fit mem
  have keep : Unpublished os.profile a.b (bytes s.mem) (bytes u.mem) :=
    fun a ok _ => edit.outside g fit a ok
  have live : ScanAt a u 1639 {q with x25519 := true} mark := by
    refine ⟨⟨fr,f.live,p1,f.sp,f.ambient,keptLocal g edit (by decide) f.bank⟩,v.outside.trans keep,
      v.deferred.preserved g keep,v.conn,v.limit,v.work,v.tls,v.base,?_,?_,?_,v.direction,?_⟩
    · rw [edit.atWord g (by cases os <;> decide) (by decide)]
      exact v.key
    · rw [edit.atWord g (by cases os <;> decide) (by decide)]
      exact v.group
    · rw [mem,Quic.StreamFree.Registered.wordWritten,OfferList.groupFlag]
    · intro data eq
      rw [edit.atWord g (k := 80) (by cases os <;> decide) (by decide),
          edit.atWord g (k := 88) (by cases os <;> decide) (by decide)]
      exact v.params _ eq
  have saved : wordAt (bytes u.mem) (cell os.profile a.b 16) = last := by
    rw [edit.atWord g (by cases os <;> decide) (by decide),h.endPtr]
  refine ⟨_,run,⟨live,⟨h.val.input.span.preserved g keep,h.val.input.extent⟩,h.val.next,h.val.value,
    h.val.bound,h.val.limit⟩,saved⟩

def secondGroupMarkLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1649,5,[(.read,cell p b 0,8),(.write,cell p b 0,8)]⟩,
   ⟨b.entry+1654,5,[]⟩]

theorem secondGroupMarkScope (e : Loaded l a) : Scoped os.profile a.b (secondGroupMarkLog os.profile a.b) := by
  have g := e.geometry
  have w (d : Nat) (small : d ≤ 24) : writes os.profile a.b (cell os.profile a.b d) 8 := by
    have room : 32 ≤ frame os.profile := by cases os <;> decide
    exact .inr (.inl (g.frameWord (off := d) (by omega) (by decide)))
  refine Scoped.cons (g.observed (d := 1649) (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact (show reads os.profile a.b (cell os.profile a.b 0) 8 from
        .inr (.inr (.inl (g.frameRead (d := 0) (by cases os <;> decide) (by decide)))))
    · exact w 0 (by decide)
  refine Scoped.cons (g.observed (d := 1654) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem secondGroupMark (e : Loaded l a) (c : Children Cpu)
    (h : ElementAt a s 1649 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((secondGroupMarkLog os.profile a.b).map Observation.step) s t ∧
      ElementAt a t 1507 cur last xs ys {q with p256 := true} mark n := by
  have v := h.val.scan
  have f := v.exit
  have p0 := f.pc
  let u := inst1649 s
  have g := e.geometry
  have fit : 0 + 8 ≤ frame os.profile := by cases os <;> decide
  have can : writes os.profile a.b (cell os.profile a.b 0) 8 :=
    .inr (.inl (g.frameWord (off := 0) fit (by decide)))
  have r0 := at_inst1649 (s := s) e f.frame f.live p0
  have p1 : u.rip = a.b.entry + 1654 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have addr : s.regs.rsp = cell os.profile a.b 0 := by simp [f.sp,cell]
  have old : s.mem.readSize .q s.regs.rsp = indicators q := by
    rw [addr,read_word _ _ (g.frameFit (d := 0) fit),v.flags]
  obtain ⟨fr,mem⟩ := store_at (s := s) (t := u) (w := (indicators q ||| 64))
    e f.frame can (by rw [← addr,← old];rfl)
  have r1 := at_inst1654 (s := u) e fr f.live p1
  have path : Path engine os.profile a.b (secondGroupMarkLog os.profile a.b) s (inst1654 u) := by
    unfold secondGroupMarkLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1] using r0.append r1
  have run := Route.block (c := c) path (secondGroupMarkScope e)
  have target : u.rip+5+(-152) = a.b.entry+1507 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+1507) = true :=
    (e.executable _ (g.site (d := 1507) (by rw [size os];decide))).2
  rw [inst1654,target,Cpu.setRipChecked,if_pos canon] at run
  have edit := Edit.word g fit mem
  have keep : Unpublished os.profile a.b (bytes s.mem) (bytes u.mem) :=
    fun a ok _ => edit.outside g fit a ok
  have live : ScanAt a u 1654 {q with p256 := true} mark := by
    refine ⟨⟨fr,f.live,p1,f.sp,f.ambient,keptLocal g edit (by decide) f.bank⟩,v.outside.trans keep,
      v.deferred.preserved g keep,v.conn,v.limit,v.work,v.tls,v.base,?_,?_,?_,v.direction,?_⟩
    · rw [edit.atWord g (by cases os <;> decide) (by decide)]
      exact v.key
    · rw [edit.atWord g (by cases os <;> decide) (by decide)]
      exact v.group
    · rw [mem,Quic.StreamFree.Registered.wordWritten,OfferList.p256Flag]
    · intro data eq
      rw [edit.atWord g (k := 80) (by cases os <;> decide) (by decide),
          edit.atWord g (k := 88) (by cases os <;> decide) (by decide)]
      exact v.params _ eq
  have saved : wordAt (bytes u.mem) (cell os.profile a.b 16) = last := by
    rw [edit.atWord g (by cases os <;> decide) (by decide),h.endPtr]
  refine ⟨_,run,⟨?_,⟨h.val.input.span.preserved g keep,h.val.input.extent⟩,h.val.next,h.val.value,
    h.val.bound,h.val.limit⟩,saved⟩
  exact ⟨⟨fr,f.live,rfl,f.sp,f.ambient,live.exit.bank⟩,live.outside,live.deferred,live.conn,
    live.limit,live.work,live.tls,live.base,live.key,live.group,live.flags,live.direction,live.params⟩

end Quic.OnClientHello.X86_64.Inner
