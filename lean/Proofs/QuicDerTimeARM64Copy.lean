import Proofs.QuicDerTimeARM64Store

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {n i : Nat}

theorem stageBase (os : OS) (b : Buffers) : b.stage os.profile = frameBase b + 96 := by
  cases os <;> rfl

def copyLog0 (b : Buffers) (n i : Nat) (os : OS) : List Event :=
  [⟨b.entry + 116,4,[(.read,fromField b n i 0,1)]⟩,
   ⟨b.entry + 120,4,[(.write,toStage os.profile b 0,1)]⟩]

theorem copy0 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (fit : 0+1 ≤ count n i) (it : Iteration a s n i 116)
    (sofar : Copied os.profile a.b (piece a.input n i) 0 (bytes s.mem)) :
    ∃ t, Runs a (copyLog0 a.b n i os) s t ∧ Iteration a t n i 124 ∧
      Copied os.profile a.b (piece a.input n i) 1 (bytes t.mem) := by
  have g := e.geometry
  have rd := e.source.fieldInside g sh hi fit (by decide)
  have wr := g.copyArea (k := 0) (w := 1) (by decide)
  have src : reg s 19 + 0 = fromField a.b n i 0 := by rw [it.cursor.pos]; rfl
  have dst : s.sp + 104 = toStage os.profile a.b 0 := by
    rw [it.stack,toStage,stageBase]
    bv_omega
  let u := op39400269 s
  let v := op3901a3e9 u
  have p := it.atPC
  have m : At a u 120 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have first := site29 e p (p.frame.read e _ _ (.inr (.inl (by rw [src]; exact rd))))
  have last := site30 e m (aligned_sp e it.stack)
    (m.frame.write e _ _ (.inr (by change inside _ (s.sp+104) _;rw [dst];exact wr)))
  have mem : v.mem = s.mem.write8 (toStage os.profile a.b 0)
      (s.mem.read8 (fromField a.b n i 0)) := by
    rw [←src,←dst]
    change s.mem.write8 _ (((s.mem.read8 _).setWidth 64).setWidth 8) = _
    simp
    rfl
  have frame : Framed a v := frameByte p.frame _ _
    (by simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl,toStage,BitVec.add_zero] using
      (g.write_byte (.inr wr) (i := 0) (by decide))) mem
  have moveEq : bytes v.mem = Registered.move os.profile a.b n i 0 1 (bytes s.mem) := by
    rw [mem,copyByte]
    rfl
  have change : Work os.profile a.b (bytes s.mem) (bytes v.mem) := by
    rw [moveEq]
    exact Work.stage (k := 0) (w := 1) (by decide) (transfer_work g (by decide))
  refine ⟨v,?_,⟨?_,bank_update e it.bank change.localChange,
    it.parsed.work g (by omega) change,⟨?_,m.live,frame⟩,it.stack⟩,?_⟩
  · have path := first.append last
    have ud : u.sp + 104 = toStage os.profile a.b 0 := dst
    simp only [observe,List.cons_append,List.nil_append,ud,it.cursor.pos] at path
    unfold copyLog0 fromField
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero]
    exact path
  · have c := it.cursor
    exact ⟨c.pos,c.width,c.ptr,c.stop,c.tag,c.out,c.vector,c.thread,c.fpsr,c.reserved⟩
  · change u.pc + 4 = _
    rw [m.pc,BitVec.add_assoc]
    rfl
  · rw [moveEq]
    exact sofar.move g e.source it.bank.view sh hi fit (by decide)

def copyLog1 (b : Buffers) (n i : Nat) (os : OS) : List Event :=
  [⟨b.entry + 124,4,[(.read,fromField b n i 1,1)]⟩,
   ⟨b.entry + 128,4,[(.write,toStage os.profile b 1,1)]⟩]

theorem copy1 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (fit : 1+1 ≤ count n i) (it : Iteration a s n i 124)
    (sofar : Copied os.profile a.b (piece a.input n i) 1 (bytes s.mem)) :
    ∃ t, Runs a (copyLog1 a.b n i os) s t ∧ Iteration a t n i 132 ∧
      Copied os.profile a.b (piece a.input n i) 2 (bytes t.mem) := by
  have g := e.geometry
  have rd := e.source.fieldInside g sh hi fit (by decide)
  have wr := g.copyArea (k := 1) (w := 1) (by decide)
  have src : reg s 19 + 1 = fromField a.b n i 1 := by rw [it.cursor.pos]; rfl
  have dst : s.sp + 105 = toStage os.profile a.b 1 := by
    rw [it.stack,toStage,stageBase]
    bv_omega
  let u := op39400669 s
  let v := op3901a7e9 u
  have p := it.atPC
  have m : At a u 128 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have first := site31 e p (p.frame.read e _ _ (.inr (.inl (by rw [src]; exact rd))))
  have last := site32 e m (aligned_sp e it.stack)
    (m.frame.write e _ _ (.inr (by change inside _ (s.sp+105) _;rw [dst];exact wr)))
  have mem : v.mem = s.mem.write8 (toStage os.profile a.b 1)
      (s.mem.read8 (fromField a.b n i 1)) := by
    rw [←src,←dst]
    change s.mem.write8 _ (((s.mem.read8 _).setWidth 64).setWidth 8) = _
    simp
    rfl
  have frame : Framed a v := frameByte p.frame _ _
    (by simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl,toStage,BitVec.add_zero] using
      (g.write_byte (.inr wr) (i := 0) (by decide))) mem
  have moveEq : bytes v.mem = Registered.move os.profile a.b n i 1 1 (bytes s.mem) := by
    rw [mem,copyByte]
    rfl
  have change : Work os.profile a.b (bytes s.mem) (bytes v.mem) := by
    rw [moveEq]
    exact Work.stage (k := 1) (w := 1) (by decide) (transfer_work g (by decide))
  refine ⟨v,?_,⟨?_,bank_update e it.bank change.localChange,
    it.parsed.work g (by omega) change,⟨?_,m.live,frame⟩,it.stack⟩,?_⟩
  · have path := first.append last
    have ud : u.sp + 105 = toStage os.profile a.b 1 := dst
    simp only [observe,List.cons_append,List.nil_append,ud,src] at path
    exact path
  · have c := it.cursor
    exact ⟨c.pos,c.width,c.ptr,c.stop,c.tag,c.out,c.vector,c.thread,c.fpsr,c.reserved⟩
  · change u.pc + 4 = _
    rw [m.pc,BitVec.add_assoc]
    rfl
  · rw [moveEq]
    exact sofar.move g e.source it.bank.view sh hi fit (by decide)

def copyLog2 (b : Buffers) (n i : Nat) (os : OS) : List Event :=
  [⟨b.entry + 140,4,[(.read,fromField b n i 2,1)]⟩,
   ⟨b.entry + 144,4,[(.write,toStage os.profile b 2,1)]⟩]

theorem copy2 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (fit : 2+1 ≤ count n i) (it : Iteration a s n i 140)
    (sofar : Copied os.profile a.b (piece a.input n i) 2 (bytes s.mem)) :
    ∃ t, Runs a (copyLog2 a.b n i os) s t ∧ Iteration a t n i 148 ∧
      Copied os.profile a.b (piece a.input n i) 3 (bytes t.mem) := by
  have g := e.geometry
  have rd := e.source.fieldInside g sh hi fit (by decide)
  have wr := g.copyArea (k := 2) (w := 1) (by decide)
  have src : reg s 19 + 2 = fromField a.b n i 2 := by rw [it.cursor.pos]; rfl
  have dst : s.sp + 106 = toStage os.profile a.b 2 := by
    rw [it.stack,toStage,stageBase]
    bv_omega
  let u := op39400a69 s
  let v := op3901abe9 u
  have p := it.atPC
  have m : At a u 144 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have first := site35 e p (p.frame.read e _ _ (.inr (.inl (by rw [src]; exact rd))))
  have last := site36 e m (aligned_sp e it.stack)
    (m.frame.write e _ _ (.inr (by change inside _ (s.sp+106) _;rw [dst];exact wr)))
  have mem : v.mem = s.mem.write8 (toStage os.profile a.b 2)
      (s.mem.read8 (fromField a.b n i 2)) := by
    rw [←src,←dst]
    change s.mem.write8 _ (((s.mem.read8 _).setWidth 64).setWidth 8) = _
    simp
    rfl
  have frame : Framed a v := frameByte p.frame _ _
    (by simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl,toStage,BitVec.add_zero] using
      (g.write_byte (.inr wr) (i := 0) (by decide))) mem
  have moveEq : bytes v.mem = Registered.move os.profile a.b n i 2 1 (bytes s.mem) := by
    rw [mem,copyByte]
    rfl
  have change : Work os.profile a.b (bytes s.mem) (bytes v.mem) := by
    rw [moveEq]
    exact Work.stage (k := 2) (w := 1) (by decide) (transfer_work g (by decide))
  refine ⟨v,?_,⟨?_,bank_update e it.bank change.localChange,
    it.parsed.work g (by omega) change,⟨?_,m.live,frame⟩,it.stack⟩,?_⟩
  · have path := first.append last
    have ud : u.sp + 106 = toStage os.profile a.b 2 := dst
    simp only [observe,List.cons_append,List.nil_append,ud,src] at path
    exact path
  · have c := it.cursor
    exact ⟨c.pos,c.width,c.ptr,c.stop,c.tag,c.out,c.vector,c.thread,c.fpsr,c.reserved⟩
  · change u.pc + 4 = _
    rw [m.pc,BitVec.add_assoc]
    rfl
  · rw [moveEq]
    exact sofar.move g e.source it.bank.view sh hi fit (by decide)

def copyLog3 (b : Buffers) (n i : Nat) (os : OS) : List Event :=
  [⟨b.entry + 148,4,[(.read,fromField b n i 3,1)]⟩,
   ⟨b.entry + 152,4,[(.write,toStage os.profile b 3,1)]⟩]

theorem copy3 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (fit : 3+1 ≤ count n i) (it : Iteration a s n i 148)
    (sofar : Copied os.profile a.b (piece a.input n i) 3 (bytes s.mem)) :
    ∃ t, Runs a (copyLog3 a.b n i os) s t ∧ Iteration a t n i 156 ∧
      Copied os.profile a.b (piece a.input n i) 4 (bytes t.mem) := by
  have g := e.geometry
  have rd := e.source.fieldInside g sh hi fit (by decide)
  have wr := g.copyArea (k := 3) (w := 1) (by decide)
  have src : reg s 19 + 3 = fromField a.b n i 3 := by rw [it.cursor.pos]; rfl
  have dst : s.sp + 107 = toStage os.profile a.b 3 := by
    rw [it.stack,toStage,stageBase]
    bv_omega
  let u := op39400e69 s
  let v := op3901afe9 u
  have p := it.atPC
  have m : At a u 152 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have first := site37 e p (p.frame.read e _ _ (.inr (.inl (by rw [src]; exact rd))))
  have last := site38 e m (aligned_sp e it.stack)
    (m.frame.write e _ _ (.inr (by change inside _ (s.sp+107) _;rw [dst];exact wr)))
  have mem : v.mem = s.mem.write8 (toStage os.profile a.b 3)
      (s.mem.read8 (fromField a.b n i 3)) := by
    rw [←src,←dst]
    change s.mem.write8 _ (((s.mem.read8 _).setWidth 64).setWidth 8) = _
    simp
    rfl
  have frame : Framed a v := frameByte p.frame _ _
    (by simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl,toStage,BitVec.add_zero] using
      (g.write_byte (.inr wr) (i := 0) (by decide))) mem
  have moveEq : bytes v.mem = Registered.move os.profile a.b n i 3 1 (bytes s.mem) := by
    rw [mem,copyByte]
    rfl
  have change : Work os.profile a.b (bytes s.mem) (bytes v.mem) := by
    rw [moveEq]
    exact Work.stage (k := 3) (w := 1) (by decide) (transfer_work g (by decide))
  refine ⟨v,?_,⟨?_,bank_update e it.bank change.localChange,
    it.parsed.work g (by omega) change,⟨?_,m.live,frame⟩,it.stack⟩,?_⟩
  · have path := first.append last
    have ud : u.sp + 107 = toStage os.profile a.b 3 := dst
    simp only [observe,List.cons_append,List.nil_append,ud,src] at path
    exact path
  · have c := it.cursor
    exact ⟨c.pos,c.width,c.ptr,c.stop,c.tag,c.out,c.vector,c.thread,c.fpsr,c.reserved⟩
  · change u.pc + 4 = _
    rw [m.pc,BitVec.add_assoc]
    rfl
  · rw [moveEq]
    exact sofar.move g e.source it.bank.view sh hi fit (by decide)

end Quic.DerTime.ARM64
