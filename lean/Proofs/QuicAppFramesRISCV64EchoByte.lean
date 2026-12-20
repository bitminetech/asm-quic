import Proofs.QuicAppFramesEcho
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64EchoSites

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.Put24.Contract (Profile)
variable {start i n : Nat}

def echoSource (b : Buffers) (i : Nat) := StreamRead.address (b.connection+2376) i

theorem echoSourceNext (b : Buffers) (i : Nat) :
    echoSource b i + 1 = echoSource b (i+1) := by
  simp only [echoSource,StreamRead.address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem echoRange (g : Geometry .linuxRV a.b) (hi : i < 8) :
    inside a.b.state (echoSource a.b i) 1 :=
  subinside g.echoRead (inside_offset (subvalid g.state g.echoRead)
    (d := i) (w := 1) (by change i+1 ≤ 8;omega) (by decide))

def echoStep (b : Buffers) (start i : Nat) : List Event :=
  [⟨address b.entry 218,fetchWidth (address b.entry 218) 218,[(.read,echoSource b i,1)]⟩,
   ⟨address b.entry 222,fetchWidth (address b.entry 222) 222,[(.write,fieldDest b start i,1)]⟩,
   ⟨address b.entry 226,fetchWidth (address b.entry 226) 226,[]⟩,
   ⟨address b.entry 228,fetchWidth (address b.entry 228) 228,[]⟩,
   ⟨address b.entry 230,fetchWidth (address b.entry 230) 230,[]⟩,
   ⟨address b.entry 232,fetchWidth (address b.entry 232) 232,[]⟩]

structure EchoAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine)
    (pc start i n : Nat) : Prop where
  active : Active l a s pc start
  remaining : i+n = 8
  fit : start+9 ≤ a.b.q.room
  source : HasWord s 11 (echoSource a.b i)
  dest : HasWord s 10 (fieldDest a.b (start+1) i)
  count : HasWord s 12 (BitVec.ofNat 64 n)

private theorem echoEvents (e : Loaded l a) (start i : Nat)
    (s u v y z : RAMMachine) (src : reg s .x11 = echoSource a.b i)
    (dst : reg u .x10 = fieldDest a.b start i) :
    (echoStep a.b start i).take 5 =
      [observe (address l.actualEntry 218) 218 s,
       observe (address l.actualEntry 222) 222 u,
       observe (address l.actualEntry 226) 226 v,
       observe (address l.actualEntry 228) 228 y,
       observe (address l.actualEntry 230) 230 z] := by
  unfold echoStep
  rw [e.located.entry,← src,← dst]
  rfl

theorem copyEchoByte (e : Loaded l a) (m : EchoAt l a s 218 start i (n+1)) :
    ∃ t, Path engine .linuxRV a.b ((echoStep a.b (start+1) i).take 5) s t ∧
      EchoAt l a t 232 start (i+1) n ∧
      ByteWrite (bytes a s) (bytes a t) (fieldDest a.b (start+1) i) (bytes a s (echoSource a.b i).toNat) := by
  have g := e.geometry
  have h := m.active.atSite
  have endAt := m.remaining
  have hit : i < 8 := by omega
  have dst := m.dest
  have read : canRead a.b (echoSource a.b i) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inl (echoRange g hit)⟩
  have write : canWrite a.b (fieldDest a.b (start+1) i) 1 :=
    ⟨.inl rfl,Nat.mod_one _,g.atByteWrite (n := start + 1 + i) (by have := m.fit;omega)⟩
  obtain ⟨r0,p1⟩ := one_load1 e h (src := 11) (dst := 13) (by decide +kernel)
    (inst218 s (e.controls _ h.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ m.source 0 rfl
    (echoSource a.b i) (BitVec.add_zero _) read (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [readByte] at r0 p1
  let x := bytes a s (echoSource a.b i).toNat
  let u := regStep l.actualEntry 218 s 13 (x.toBitVec.zeroExtend 64)
  have widen : instructionWidth 218 = 4 := by rfl
  rw [widen] at p1
  change At (a := a) l u 222 at p1
  have d1 : HasWord u 10 (fieldDest a.b (start+1) i) := dst.regKeep (by decide)
  have value : HasWord u 13 (x.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_store1 e p1 (base := 10) (src := 13) (by decide +kernel)
    (inst222 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (fieldDest a.b (start+1) i) d1 value 0 rfl (BitVec.add_zero _) write write.2.1
  have trunc : (x.toBitVec.zeroExtend 64).setWidth (8*1) = x.toBitVec := by simp
  rw [trunc] at r1 p2
  let v := storeStep l.actualEntry 222 u (a.physical (fieldDest a.b (start+1) i)) 1 x.toBitVec
  rw [show instructionWidth 222 = 4 by rfl] at p2
  change At (a := a) l v 226 at p2
  have wrote : ByteWrite (bytes a s) (bytes a v) (fieldDest a.b (start+1) i) x :=
    byteWrite e (stage l.actualEntry 222 u) write x.toBitVec
  have kept {d : Nat} {y : Address} (before : HasWord s d y) (ne : xreg d ≠ xreg 13) :
      HasWord v d y := by
    have inU : HasWord u d y := before.regKeep ne
    exact inU.storeKeep
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 11) (dst := 11) (by decide +kernel)
    (inst226 v (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ (kept m.source (by decide)) 1 rfl
  let y := regStep l.actualEntry 226 v 11 (echoSource a.b i+1)
  rw [show instructionWidth 226 = 2 by rfl] at p3
  change At (a := a) l y 228 at p3
  have src3 : HasWord y 11 (echoSource a.b (i+1)) := by
    rw [← echoSourceNext]; exact word_set (validReg _ (by decide)) _
  have dst3 : HasWord y 10 (fieldDest a.b (start+1) i) := (kept dst (by decide)).regKeep (by decide)
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 10) (dst := 10) (by decide +kernel)
    (inst228 y (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ dst3 1 rfl
  let z := regStep l.actualEntry 228 y 10 (fieldDest a.b (start+1) i+1)
  rw [show instructionWidth 228 = 2 by rfl] at p4
  change At (a := a) l z 230 at p4
  have src4 : HasWord z 11 (echoSource a.b (i+1)) := src3.regKeep (by decide)
  have dst4 : HasWord z 10 (fieldDest a.b (start+1) (i+1)) := by
    rw [← destNext a.b (start+1) i];exact word_set (validReg _ (by decide)) _
  have stable {d : Nat} {q : Address} (before : HasWord s d q) (ne : xreg d ≠ xreg 13)
      (ns : xreg d ≠ xreg 11) (nd : xreg d ≠ xreg 10) : HasWord z d q := by
    have mid : HasWord y d q := (kept before ne).regKeep ns
    exact mid.regKeep nd
  have left : HasWord z 12 (BitVec.ofNat 64 (n+1)) := stable m.count (by decide) (by decide) (by decide)
  obtain ⟨r4,p5⟩ := one_addi e p4 (src := 12) (dst := 12) (by decide +kernel)
    (inst230 z (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ left (-1#12) rfl
  have sub : BitVec.ofNat 64 (n+1) + sign_extend (m := 64) (-1#12) = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [sub] at r4 p5
  let t := regStep l.actualEntry 230 z 12 (BitVec.ofNat 64 n)
  rw [show instructionWidth 230 = 2 by rfl] at p5
  change At (a := a) l t 232 at p5
  have srcReg : reg s .x11 = echoSource a.b i := by
    have regOK : s.regs.get? .x11 = some (echoSource a.b i) := m.source
    simp [reg,regOK]
  have dstReg : reg u .x10 = fieldDest a.b (start+1) i := by
    have regOK : u.regs.get? .x10 = some (fieldDest a.b (start+1) i) := d1
    simp [reg,regOK]
  have log : Path engine .linuxRV a.b ((echoStep a.b (start+1) i).take 5) s t := by
    rw [echoEvents e (start+1) i s u v y z srcReg dstReg]
    exact r0.path.append (r1.path.append (r2.path.append (r3.path.append r4.path)))
  have h1 := m.active.regNext p1 (by decide)
  have h2 := h1.storeNext p2
  have h3 := h2.regNext p3 (by decide)
  have h4 := h3.regNext p4 (by decide)
  have h5 := h4.regNext p5 (by decide)
  have last : HasWord t 12 (BitVec.ofNat 64 n) :=
    word_set (base := l.actualEntry) (off := 230) (s := z) (validReg 12 (by decide)) _
  exact ⟨t,log,⟨h5,by omega,m.fit,src4.regKeep (by decide),dst4.regKeep (by decide),last⟩,wrote⟩

end Quic.AppFrames.RISCV64
