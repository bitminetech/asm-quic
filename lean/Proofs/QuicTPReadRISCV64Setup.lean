import Proofs.QuicTPReadRISCV64SetupLog

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 270000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

structure Prepared (l : Load .linuxRV) (a : Invocation) (k : ReadKind) (s t : RAMMachine)
    (cur last : Address) (wire : Wire) : Prop where
  pc : At (a := a) l t (byteOffset k)
  src : HasWord t 10 cur
  slot : HasWord t 14 (a.b.slot .linuxRV)
  len : HasWord t 13 (count wire)
  index : HasWord t 15 0
  kept : SetupKept s t
  args : Arguments .linuxRV a.b (bytes a s) (bytes a t) cur last wire

structure Measured (l : Load .linuxRV) (a : Invocation) (k : ReadKind) (s t : RAMMachine)
    (cur last : Address) : Prop where
  pc : At (a := a) l t (readOffset k+12)
  src : HasWord t 10 cur
  sp : HasWord t 2 (a.b.fp .linuxRV)
  lim : HasWord t 14 8
  len : HasWord t 13 (last-cur)
  kept : SetupKept s t
  saved : bytes a t = written (bytes a s) (arg .linuxRV a.b 32) cur

theorem bytesReg {base value : Address} {off dst : Nat} :
    bytes a (regStep base off s dst value) = bytes a s := bytes_mem_congr rfl

theorem bytesSkip {base : Address} {off : Nat} :
    bytes a (skipStep base off s) = bytes a s := bytes_mem_congr rfl

theorem bytesJump {base value : Address} {off : Nat} :
    bytes a (jumpStep base off s value) = bytes a s := bytes_mem_congr rfl

theorem measureLog (k : ReadKind) (b : Buffers) (u v : RAMMachine)
    (sp : HasWord s 2 (b.fp .linuxRV)) :
    [observe (address b.entry (readOffset k+4)) (readOffset k+4) s,
      observe (address b.entry (readOffset k+6)) (readOffset k+6) u,
      observe (address b.entry (readOffset k+10)) (readOffset k+10) v] =
      (capLog k b).take 3 := by
  have dst : reg s .x2 + 144 = arg .linuxRV b 32 := by
    rw [reg2 sp]
    change _ = b.fp .linuxRV + 112 + 32
    rw [BitVec.add_assoc];rfl
  unfold capLog
  rw [← dst]
  cases k <;> rfl

theorem measure (k : ReadKind) (e : Loaded l a)
    (p1 : At (a := a) l s (readOffset k+4))
    (sp : HasWord s 2 (a.b.fp .linuxRV)) (src : HasWord s 10 cur) (bound : HasWord s 11 last) :
    ∃ t, Path engine .linuxRV a.b
      ((capLog k a.b).take 3) s t ∧
      Measured l a k s t cur last := by
  have g := e.geometry
  have dst : a.b.fp .linuxRV + 144 = arg .linuxRV a.b 32 := by
    change _ = a.b.fp .linuxRV + 112 + 32
    rw [BitVec.add_assoc];rfl
  have ok : canWrite a.b (arg .linuxRV a.b 32) 8 ∧ (arg .linuxRV a.b 32).toNat + 8 ≤ 2^64 := by
    rw [← dst]
    exact wordSlot (a := a) g (d := 144) (by decide) (by decide)
  let u := storeStep l.actualEntry (readOffset k+4) s (a.physical (arg .linuxRV a.b 32)) 8 (cur.setWidth (8*8))
  obtain ⟨r1,p2⟩ := one_store8 e p1 (base := 2) (src := 10) (readSite1 k)
    (readDecode1 k s (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ cur (arg .linuxRV a.b 32) sp src 144 rfl dst ok.1 ok.1.2.1
  rw [readWidth1 k] at p2
  change At (a := a) l u (readOffset k+6) at p2
  have path1 := r1.path
  have src2 : HasWord u 10 cur := src.storeKeep
  have bound2 : HasWord u 11 last := bound.storeKeep
  obtain ⟨r2,p3⟩ := one_sub e p2 (lhs := 11) (rhs := 10) (dst := 13) (readSite2 k)
    (readDecode2 k u (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ bound2 src2 rfl
  let v := regStep l.actualEntry (readOffset k+6) u 13 (last-cur)
  rw [readWidth2 k] at p3
  change At (a := a) l v (readOffset k+10) at p3
  have len : HasWord v 13 (last-cur) := word_set (validReg _ (by decide)) _
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 0) (dst := 14) (readSite3 k)
    (readDecode3 k v (e.controls _ p3.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 8 rfl
  rw [show (0 : Address) + sign_extend (m := 64) (8 : BitVec 12) = 8 by rfl] at r3 p4
  let w := regStep l.actualEntry (readOffset k+10) v 14 8
  rw [readWidth3 k] at p4
  change At (a := a) l w (readOffset k+12) at p4
  have keep : SetupKept s s := fun _ _ => rfl
  have keep2 : SetupKept s u := keep.store
  have keep3 : SetupKept s v := keep2.move (by simp [xreg])
  refine ⟨w,?_,p4,(src2.regKeep (by decide)).regKeep (by decide),
    (sp.storeKeep.regKeep (by decide)).regKeep (by decide),word_set (validReg _ (by decide)) _,
    len.regKeep (by decide),keep3.move (by simp [xreg]),?_⟩
  · have path := path1.append (r2.path.append r3.path)
    have log := measureLog k a.b u v sp
    rw [e.located.entry] at log
    rw [← log]
    exact path
  · rw [show bytes a w = bytes a v from bytesReg,
      show bytes a v = bytes a u from bytesReg]
    exact slot_store (s := s) (off := readOffset k+4) (w := cur) e ok

variable {origin : RAMMachine} {k : ReadKind}

structure Capped (l : Load .linuxRV) (a : Invocation) (k : ReadKind)
    (s t : RAMMachine) (cur : Address) (wire : Wire) : Prop where
  pc : At (a := a) l t (readOffset k+18)
  src : HasWord t 10 cur
  sp : HasWord t 2 (a.b.fp .linuxRV)
  len : HasWord t 13 (count wire)
  kept : SetupKept s t
  saved : bytes a t = written (bytes a s) (arg .linuxRV a.b 32) cur

def chooseLog (k : ReadKind) (b : Buffers) (wire : Wire) :=
  capLog k b ++ if wire.length ≤ 8 then [] else moveLog k b

theorem cap (e : Loaded l a) (c : Children RAMMachine)
    (seg : Segment a.b (bytes a origin) cur last wire)
    (prefixPath : Path engine .linuxRV a.b ((capLog k a.b).take 3) origin s)
    (h : Measured l a k origin s cur last) :
    ∃ t, Route engine .linuxRV a.b c ((chooseLog k a.b wire).map Observation.step) origin t ∧
      Capped l a k origin t cur wire := by
  have step := one_branch e h.pc (lhs := 14) (rhs := 13) (target := readOffset k+18)
    (readSite4 k) (readDecode4 k s (e.controls _ h.pc.frame).2.2) .ge 6 8 (last-cur)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h.lim h.len rfl
    (by unfold address;simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl) (by cases k <;> decide)
  have log : (capLog k a.b).take 3 ++
      [observe (address l.actualEntry (readOffset k+12)) (readOffset k+12) s] = capLog k a.b := by
    rw [← e.located.entry]
    cases k <;> rfl
  have val : (last-cur).toNat = wire.length := by
    rw [seg.distance,BitVec.toNat_ofNat]
    have := seg.size
    exact Nat.mod_eq_of_lt (by omega)
  have num := seg.count_min
  rw [val] at num
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at step
  have eq : (8 : Address).toNat = 8 := rfl
  simp only [readWidth4 k,val,eq] at step
  unfold chooseLog
  by_cases short : wire.length ≤ 8
  · simp only [short,decide_true,if_true,List.append_nil] at step num ⊢
    have path := prefixPath.append step.1.path
    rw [log] at path
    refine ⟨_,.block path (capScope k e),step.2,h.src.jump,h.sp.jump,?_,h.kept.jump,?_⟩
    · rw [num]; exact h.len.jump
    · rw [bytesJump];exact h.saved
  · simp only [short,decide_false,Bool.false_eq_true,if_false] at step num ⊢
    let u := skipStep l.actualEntry (readOffset k+12) s
    have p5 : At (a := a) l u (readOffset k+16) := step.2
    obtain ⟨r5,p6⟩ := one_add e p5 (lhs := 0) (rhs := 14) (dst := 13) (readSite5 k)
      (readDecode5 k u (e.controls _ p5.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
      (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 8 rfl h.lim.skip rfl
    rw [show (0 : Address) + 8 = 8 by rfl] at r5 p6
    rw [readWidth5 k] at p6
    let v := regStep l.actualEntry (readOffset k+16) u 13 8
    change At (a := a) l v (readOffset k+18) at p6
    have path := prefixPath.append step.1.path
    rw [log] at path
    have move : [observe (address l.actualEntry (readOffset k+16)) (readOffset k+16) u] = moveLog k a.b := by
      rw [← e.located.entry]
      cases k <;> rfl
    have path' := path.append r5.path
    rw [move] at path'
    refine ⟨v,.block path' ((capScope k e).append (moveScope k e)),p6,h.src.skip.regKeep (by decide),
      h.sp.skip.regKeep (by decide),?_,h.kept.skip.move (by simp [xreg]),?_⟩
    · rw [num];exact word_set (validReg _ (by decide)) _
    · rw [show bytes a v = bytes a u from bytesReg]
      rw [show bytes a u = bytes a s from bytesSkip];exact h.saved

theorem saveCount (e : Loaded l a) (c : Children RAMMachine)
    (h : Capped l a k origin s cur wire) :
    ∃ t, Route engine .linuxRV a.b c ((saveLog k a.b).map Observation.step) s t ∧
      Prepared l a k origin t cur last wire := by
  have g := e.geometry
  have dst : a.b.fp .linuxRV + 120 = arg .linuxRV a.b 8 := by
    change _ = a.b.fp .linuxRV + 112 + 8
    rw [BitVec.add_assoc];rfl
  have ok : canWrite a.b (arg .linuxRV a.b 8) 8 ∧ (arg .linuxRV a.b 8).toNat + 8 ≤ 2^64 := by
    rw [← dst]
    exact wordSlot (a := a) g (d := 120) (by decide) (by decide)
  let u := storeStep l.actualEntry (readOffset k+18) s (a.physical (arg .linuxRV a.b 8)) 8
    ((count wire).setWidth (8*8))
  obtain ⟨r6,p7⟩ := one_store8 e h.pc (base := 2) (src := 13) (readSite6 k)
    (readDecode6 k s (e.controls _ h.pc.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (count wire) (arg .linuxRV a.b 8) h.sp h.len 120 rfl dst ok.1 ok.1.2.1
  rw [readWidth6 k] at p7
  change At (a := a) l u (readOffset k+20) at p7
  have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.storeKeep
  obtain ⟨r7,p8⟩ := one_addi e p7 (src := 2) (dst := 14) (readSite7 k)
    (readDecode7 k u (e.controls _ p7.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp 112 rfl
  rw [show a.b.fp .linuxRV + sign_extend (m := 64) (112 : BitVec 12) = a.b.slot .linuxRV from rfl] at r7 p8
  let v := regStep l.actualEntry (readOffset k+20) u 14 (a.b.slot .linuxRV)
  rw [readWidth7 k] at p8
  change At (a := a) l v (readOffset k+22) at p8
  have slot : HasWord v 14 (a.b.slot .linuxRV) := word_set (validReg _ (by decide)) _
  obtain ⟨r8,p9⟩ := one_addi e p8 (src := 0) (dst := 15) (readSite8 k)
    (readDecode8 k v (e.controls _ p8.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  rw [show (0 : Address) + sign_extend (m := 64) (0 : BitVec 12) = 0 by rfl] at r8 p9
  let w := regStep l.actualEntry (readOffset k+22) v 15 0
  rw [readWidth8 k] at p9
  change At (a := a) l w (readOffset k+24) at p9
  rw [show readOffset k + 24 = byteOffset k by cases k <;> rfl] at p9
  have keep7 : SetupKept origin u := h.kept.store
  have keep8 : SetupKept origin v := keep7.move (by simp [xreg])
  have path : Path engine .linuxRV a.b (saveLog k a.b) s w := by
    have trace := r6.path.append (r7.path.append r8.path)
    have log : [observe (address l.actualEntry (readOffset k+18)) (readOffset k+18) s,
        observe (address l.actualEntry (readOffset k+20)) (readOffset k+20) u,
        observe (address l.actualEntry (readOffset k+22)) (readOffset k+22) v] =
        saveLog k a.b := by
      rw [← e.located.entry]
      unfold saveLog
      rw [← dst,← reg2 h.sp]
      cases k <;> rfl
    rw [← log]
    exact trace
  refine ⟨w,.block path (saveScope k e),p9,(h.src.storeKeep.regKeep (by decide)).regKeep (by decide),
    slot.regKeep (by decide),(h.len.storeKeep.regKeep (by decide)).regKeep (by decide),
    word_set (validReg _ (by decide)) _,keep8.move (by simp [xreg]),?_⟩
  rw [show bytes a w = bytes a v from bytesReg, show bytes a v = bytes a u from bytesReg]
  exact Arguments.prepare (u := bytes a s) g h.saved rfl
    (slot_store (s := s) (off := readOffset k+18) (w := count wire) e ok)

def setupLog (k : ReadKind) (b : Buffers) (wire : Wire) := chooseLog k b wire ++ saveLog k b

theorem setup (k : ReadKind) (e : Loaded l a) (c : Children RAMMachine)
    (seg : Segment a.b (bytes a s) cur last wire)
    (pc : At (a := a) l s (readOffset k+4))
    (sp : HasWord s 2 (a.b.fp .linuxRV)) (src : HasWord s 10 cur) (bound : HasWord s 11 last) :
    ∃ t, Route engine .linuxRV a.b c ((setupLog k a.b wire).map Observation.step) s t ∧
      Prepared l a k s t cur last wire := by
  obtain ⟨u,p,measured⟩ := measure k e pc sp src bound
  obtain ⟨v,r,capped⟩ := cap e c seg p measured
  obtain ⟨t,d,result⟩ := saveCount (last := last) e c capped
  rw [setupLog,List.map_append]
  exact ⟨t,r.append d,result⟩

end Quic.TPRead.RISCV64
