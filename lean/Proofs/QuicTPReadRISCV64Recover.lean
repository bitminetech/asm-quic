import Proofs.QuicTPReadRISCV64RecoverLog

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
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open EthLib.Networking.Quic (Varint)
variable {q : Pending} {src : Address} {data tail : Wire} {v : Varint}

theorem recover (k : ReadKind) (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s (readOffset k + 60) cur wire q)
    (status : HasWord s 10 (decodedStatus data))
    (reply : Reply .linuxRV a.b m (bytes a s) src last data)
    (ok : (Varint.decodeList data).toOption = some (v,tail)) :
    ∃ t, Route engine .linuxRV a.b c ((recoverLog k a.b).map Observation.step) s t ∧
      LoopAt l a t (readOffset k + 76) cur wire q ∧
      HasWord t 10 (src + BitVec.ofNat 64 (Quic.TPRead.width data)) ∧
      HasWord t 11 (BitVec.ofNat 64 v.val) ∧ bytes a t = bytes a s ∧
      (∀ j w, xreg j ≠ xreg 10 → xreg j ≠ xreg 11 → xreg j ≠ xreg 12 → HasWord s j w → HasWord t j w) := by
  have g := e.geometry
  obtain ⟨wid,val⟩ := reply.result v tail ok
  have source := reply.args.src
  have zero : decodedStatus data = 0 := by rw [decodedStatus,ok]
  rw [zero] at status
  have slot : a.b.fp .linuxRV + 112 = a.b.slot .linuxRV := by rfl
  have cell16 : cell .linuxRV a.b 128 = arg .linuxRV a.b 16 := by
    rw [arg,← slot]
    change _ = a.b.fp .linuxRV + 112 + 16
    rw [BitVec.add_assoc];rfl
  rw [← cell16] at wid
  have cell24 : cell .linuxRV a.b 136 = arg .linuxRV a.b 24 := by
    rw [arg,← slot]
    change _ = a.b.fp .linuxRV + 112 + 24
    rw [BitVec.add_assoc];rfl
  rw [← cell24] at val
  have cell32 : cell .linuxRV a.b 144 = arg .linuxRV a.b 32 := by
    rw [arg,← slot]
    change _ = a.b.fp .linuxRV + 112 + 32
    rw [BitVec.add_assoc];rfl
  rw [← cell32] at source
  obtain ⟨r0,p1⟩ := one_branch e h.pc (lhs := 10) (rhs := 0) (target := readOffset k+72)
    (recoverSite0 k) (recoverDecode0 k s (e.controls _ h.pc.frame).2.1) .ne 12 0 0
    (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl
    (by unfold address;rw [BitVec.add_assoc];cases k <;> rfl) (by cases k <;> decide)
  rw [recoverWidth0 k] at p1
  let u1 := skipStep l.actualEntry (readOffset k+60) s
  change At (a := a) l u1 (readOffset k+62) at p1
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.skip
  have mem1 : bytes a u1 = bytes a s := bytesSkip
  have m1 : mappedBytes (mapping a u1) (cell .linuxRV a.b 128) 8 = (BitVec.ofNat 64 (Quic.TPRead.width data)) := by
    rw [mappedWord (g.frameFit (d := 128) (by decide)) mem1,wid]
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 2) (dst := 12) (recoverSite1 k)
    (recoverDecode1 k u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp1 128 rfl
    (cell .linuxRV a.b 128) rfl
    ⟨by decide,(wordSlot g (d := 128) (by decide) (by decide)).1.2.1,
      .inr (.inr (g.frameRead (d := 128) (by decide) (by decide)))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [m1] at r1 p2
  rw [recoverWidth1 k] at p2
  let u2 := regStep l.actualEntry (readOffset k+62) u1 12 (BitVec.ofNat 64 (Quic.TPRead.width data))
  have word1 : HasWord u2 12 (BitVec.ofNat 64 (Quic.TPRead.width data)) := word_set (validReg _ (by decide)) _
  have mem2 : bytes a u2 = bytes a s := Eq.trans bytesReg mem1
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.regKeep (by decide)
  have m2 : mappedBytes (mapping a u2) (cell .linuxRV a.b 136) 8 = (BitVec.ofNat 64 v.val) := by
    rw [mappedWord (g.frameFit (d := 136) (by decide)) mem2,val]
  obtain ⟨r2,p3⟩ := one_load8 e p2 (src := 2) (dst := 11) (recoverSite2 k)
    (recoverDecode2 k u2 (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp2 136 rfl
    (cell .linuxRV a.b 136) rfl
    ⟨by decide,(wordSlot g (d := 136) (by decide) (by decide)).1.2.1,
      .inr (.inr (g.frameRead (d := 136) (by decide) (by decide)))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [m2] at r2 p3
  rw [recoverWidth2 k] at p3
  let u3 := regStep l.actualEntry (readOffset k+64) u2 11 (BitVec.ofNat 64 v.val)
  have word2 : HasWord u3 11 (BitVec.ofNat 64 v.val) := word_set (validReg _ (by decide)) _
  have mem3 : bytes a u3 = bytes a s := Eq.trans bytesReg mem2
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := sp2.regKeep (by decide)
  have m3 : mappedBytes (mapping a u3) (cell .linuxRV a.b 144) 8 = src := by
    rw [mappedWord (g.frameFit (d := 144) (by decide)) mem3,source]
  obtain ⟨r3,p4⟩ := one_load8 e p3 (src := 2) (dst := 10) (recoverSite3 k)
    (recoverDecode3 k u3 (e.controls _ p3.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp3 144 rfl
    (cell .linuxRV a.b 144) rfl
    ⟨by decide,(wordSlot g (d := 144) (by decide) (by decide)).1.2.1,
      .inr (.inr (g.frameRead (d := 144) (by decide) (by decide)))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [m3] at r3 p4
  rw [recoverWidth3 k] at p4
  let u4 := regStep l.actualEntry (readOffset k+66) u3 10 src
  have word3 : HasWord u4 10 src := word_set (validReg _ (by decide)) _
  have mem4 : bytes a u4 = bytes a s := Eq.trans bytesReg mem3
  obtain ⟨r4,p5⟩ := one_add e p4 (lhs := 10) (rhs := 12) (dst := 10) (recoverSite4 k)
    (recoverDecode4 k u4 (e.controls _ p4.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ word3
    ((word1.regKeep (by decide)).regKeep (by decide)) rfl
  rw [recoverWidth4 k] at p5
  let u5 := regStep l.actualEntry (readOffset k+68) u4 10 (src + BitVec.ofNat 64 (Quic.TPRead.width data))
  have next : HasWord u5 10 (src + BitVec.ofNat 64 (Quic.TPRead.width data)) :=
    word_set (validReg _ (by decide)) _
  obtain ⟨r5,p6⟩ := one_jal e p5 (dest := readOffset k+76) (recoverSite5 k)
    (recoverDecode5 k u5 (e.controls _ p5.frame).2.1) 6 rfl
    (by unfold address;rw [BitVec.add_assoc];cases k <;> rfl) (by cases k <;> decide)
  let t := jumpStep l.actualEntry (readOffset k+70) u5 (address l.actualEntry (readOffset k+76))
  have mem : bytes a t = bytes a s := Eq.trans bytesJump (Eq.trans bytesReg mem4)
  have keep (j : Nat) (w : Address) (a10 : xreg j ≠ xreg 10) (a11 : xreg j ≠ xreg 11)
      (a12 : xreg j ≠ xreg 12) (r : HasWord s j w) : HasWord t j w :=
    ((((r.skip.regKeep a12).regKeep a11).regKeep a10).regKeep a10).jump
  have log : [observe (address l.actualEntry (readOffset k+60)) (readOffset k+60) s,
      observe (address l.actualEntry (readOffset k+62)) (readOffset k+62) u1,
      observe (address l.actualEntry (readOffset k+64)) (readOffset k+64) u2,
      observe (address l.actualEntry (readOffset k+66)) (readOffset k+66) u3,
      observe (address l.actualEntry (readOffset k+68)) (readOffset k+68) u4,
      observe (address l.actualEntry (readOffset k+70)) (readOffset k+70) u5] = recoverLog k a.b := by
    rw [← e.located.entry]
    cases k <;> simp [observe,readOffset,recoverLog,reg2 sp1,reg2 sp2,reg2 sp3,cell]
  have path : Path engine .linuxRV a.b (recoverLog k a.b) s t := by
    rw [← log]
    exact r0.path.append (r1.path.append (r2.path.append (r3.path.append (r4.path.append r5.path))))
  refine ⟨t,.block path (recoverScope k e),⟨p6,?_,?_,?_,?_,?_,?_⟩,next.jump,
    ((word2.regKeep (by decide)).regKeep (by decide)).jump,mem,keep⟩
  · exact keep _ _ (by decide) (by decide) (by decide) h.sp
  · exact keep _ _ (by decide) (by decide) (by decide) h.conn
  · exact keep _ _ (by decide) (by decide) (by decide) h.cursor
  · exact keep _ _ (by decide) (by decide) (by decide) h.stop
  · exact keep _ _ (by decide) (by decide) (by decide) h.seen
  · rw [mem];exact h.mem

end Quic.TPRead.RISCV64
