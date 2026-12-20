import Proofs.QuicOnEERISCV64CopyByte

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 1000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {payload xs : Wire} {i : Nat}

theorem jumpBytes (a : Invocation) (s : RAMMachine) (base target : Address) (off : Nat) :
    bytes a (jumpStep base off s target) = bytes a s := bytes_mem_congr rfl

theorem nextByte (e : Loaded l a) (c : Children RAMMachine)
    (h : CopiedByte l a s cur payload xs q mark i) (hi : i < 9) :
    ∃ t, Route engine .linuxRV a.b c (((roundLog a.b cur i).drop 3).map Observation.step) s t ∧
      CopyAt l a t cur payload xs q mark (i+1) := by
  have st := h.stage
  have g := st.loop.scan
  have p0 := g.exit.pc
  have read := (st.input.payloadByte (i := i) (by rw [st.size];exact hi)).1
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 10) (dst := 10) (by decide +kernel)
    (inst264 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.src 1 rfl
  have eq0 : plus cur i + sign_extend (m := 64) (1 : BitVec 12) = (plus cur (i+1)) := by
    exact plus_next _ _
  rw [eq0] at r0 p1
  let u1 := regStep l.actualEntry 264 s 10 (plus cur (i+1))
  change At (a := a) l u1 266 at p1
  have g1 : ScanAt l a u1 266 q mark := g.afterReg p1 (by decide)
  have dst : HasWord u1 7 (plus a.b.tls i) := h.dst.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 7) (dst := 7) (by decide +kernel)
    (inst266 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ dst 1 rfl
  have eq1 : plus a.b.tls i + sign_extend (m := 64) (1 : BitVec 12) = (plus a.b.tls (i+1)) := by
    exact plus_next _ _
  rw [eq1] at r1 p2
  let u2 := regStep l.actualEntry 266 u1 7 (plus a.b.tls (i+1))
  change At (a := a) l u2 268 at p2
  have g2 : ScanAt l a u2 268 q mark := g1.afterReg p2 (by decide)
  have left : HasWord u2 5 (BitVec.ofNat 64 (9 - i)) := (h.left.regKeep (by decide)).regKeep (by decide)
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 5) (dst := 5) (by decide +kernel)
    (inst268 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ left (-1) rfl
  have eq2 : BitVec.ofNat 64 (9 - i) + sign_extend (m := 64) (-1 : BitVec 12) = (BitVec.ofNat 64 (9 - (i+1))) := by
    rw [← countStep hi,BitVec.sub_eq_add_neg];rfl
  rw [eq2] at r2 p3
  let u3 := regStep l.actualEntry 268 u2 5 (BitVec.ofNat 64 (9 - (i+1)))
  change At (a := a) l u3 270 at p3
  have g3 : ScanAt l a u3 270 q mark := g2.afterReg p3 (by decide)
  obtain ⟨r3,p4⟩ := one_jal e p3 (dest := 252) (by decide +kernel)
    (inst270 u3 (e.controls _ p3.frame).2.1) (-18) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 264) 264 s,observe (address l.actualEntry 266) 266 u1,
      observe (address l.actualEntry 268) 268 u2,observe (address l.actualEntry 270) 270 u3] =
      (roundLog a.b cur i).drop 3 := by rw [← e.located.entry];rfl
  have path := r0.path.append (r1.path.append (r2.path.append r3.path))
  change Path engine .linuxRV a.b [_,_,_,_] s _ at path
  rw [events] at path
  have scope : Scoped .linuxRV a.b ((roundLog a.b cur i).drop 3) :=
    fun ev he => roundScope e hi read ev (List.mem_of_mem_drop he)
  have src1 : HasWord u1 10 (plus cur (i+1)) := word_set (validReg _ (by decide)) _
  have dst2 : HasWord u2 7 (plus a.b.tls (i+1)) := word_set (validReg _ (by decide)) _
  have src3 : HasWord u3 10 (plus cur (i+1)) := (src1.regKeep (by decide)).regKeep (by decide)
  have dst3 : HasWord u3 7 (plus a.b.tls (i+1)) := dst2.regKeep (by decide)
  have left3 : HasWord u3 5 (BitVec.ofNat 64 (9 - (i+1))) := word_set (validReg _ (by decide)) _
  have cursor : HasWord u3 19 (endOf cur payload) := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact st.loop.cursor.regKeep (by decide)
  have base : HasWord u3 6 a.b.tls := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact h.base.regKeep (by decide)
  let t := jumpStep l.actualEntry 270 u3 (address l.actualEntry 252)
  have mem : bytes a t = bytes a u3 := jumpBytes a u3 _ _ _
  have orig : bytes a t = bytes a s := mem.trans (bytes_mem_congr rfl)
  refine ⟨t,.block path scope,⟨⟨⟨⟨p4,g3.exit.sp.jump,by rw [mem]; exact g3.exit.bank⟩,
    by rw [mem]; exact g3.outside,by rw [mem]; exact g3.deferred,
    g3.conn.jump,g3.limit.jump,g3.work.jump,g3.flags.jump,?_⟩,by rw [orig]; exact st.loop.input,cursor.jump⟩,
    by rw [orig]; exact st.input,st.size,by rw [orig]; exact st.count,by rw [orig]; exact st.copied⟩,src3.jump,dst3.jump,left3.jump,base.jump⟩
  intro data eq
  obtain ⟨lo,hi⟩ := g3.params data eq
  exact ⟨lo.jump,hi.jump⟩

theorem copyRound (e : Loaded l a) (c : Children RAMMachine)
    (h : CopyAt l a s cur payload xs q mark i) (hi : i < 9) :
    ∃ t, Route engine .linuxRV a.b c ((roundLog a.b cur i).map Observation.step) s t ∧
      CopyAt l a t cur payload xs q mark (i+1) := by
  obtain ⟨u,first,byte⟩ := copyByte e c h hi
  obtain ⟨t,last,done⟩ := nextByte e c byte hi
  have run := first.append last
  rw [← List.map_append,List.take_append_drop] at run
  exact ⟨_,run,done⟩

end Quic.OnEE.RISCV64
