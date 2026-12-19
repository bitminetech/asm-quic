import Proofs.QuicTPReadRISCV64TokenPath
import Proofs.QuicTPReadTokenByte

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
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def tokenCountLog (b : Buffers) : List Event :=
  [⟨address b.entry 660,fetchWidth (address b.entry 660) 660,[(.read,cell .linuxRV b 160,8)]⟩]

theorem tokenCountScope (e : Loaded l a) : Scoped .linuxRV a.b (tokenCountLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 660)
    (by change 660 + _ ≤ 1088;have := (fw 660).2;omega) (fw 660).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 160,8))
      (show reads .linuxRV a.b (cell .linuxRV a.b 160) 8 from
        .inr (.inr (g.frameRead (d := 160) (by decide) (by decide)))))) ?_
  exact .empty

theorem tokenCount (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkedAt l a s 660 cur wire q 2)
    (dst : HasWord s 10 (tokenBase .linuxRV a.b)) (src : HasWord s 11 cur)
    (finish : HasWord s 24 last) (count : wordAt (bytes a s) (cell .linuxRV a.b 160) = 16) :
    ∃ t, Route engine .linuxRV a.b c ((tokenCountLog a.b).map Observation.step) s t ∧
      MarkedAt l a t 662 cur wire q 2 ∧ HasWord t 10 (tokenBase .linuxRV a.b) ∧
      HasWord t 11 cur ∧ HasWord t 24 last ∧ HasWord t 12 16 := by
  let ptr := cell .linuxRV a.b 160
  have ok : canRead a.b ptr 8 := ⟨by decide,e.geometry.cellAligned (by decide) (by decide),
    .inr (.inr (e.geometry.frameRead (by decide) (by decide)))⟩
  obtain ⟨r,p⟩ := one_load8 e h.pc (src := 2) (dst := 12) (by decide +kernel)
    (tokenMoveDecode12 s (e.controls _ h.pc.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.sp 160 rfl ptr rfl ok
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u := regStep l.actualEntry 660 s 12 (mappedBytes (mapping a s) ptr 8)
  have stage : MarkedAt l a u 662 cur wire q 2 :=
    ⟨p,h.sp.regKeep (by decide),h.conn.regKeep (by decide),h.cursor.regKeep (by decide),
      h.stop.regKeep (by decide),h.seen.regKeep (by decide),h.mem⟩
  have val : HasWord u 12 16 := by
    have equal := (mappedWord (a := a) (s := s) (e.geometry.frameFit (d := 160) (by decide)) rfl).trans count
    rw [← equal]
    exact word_set (validReg _ (by decide)) _
  have log : [observe (address l.actualEntry 660) 660 s] = tokenCountLog a.b := by
    rw [← e.located.entry]
    simp [observe,tokenCountLog,cell,reg2 h.sp]
  rw [log] at r
  exact ⟨u,.block r.path (tokenCountScope e),stage,dst.regKeep (by decide),src.regKeep (by decide),
    finish.regKeep (by decide),val⟩

def tokenAlignLog (b : Buffers) := tokenSetupLog b ++ tokenSpillLog b ++ tokenTest12Log b

theorem tokenAlign (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkedAt l a s 630 cur wire q 2) (finish : HasWord s 24 last) :
    ∃ t, Route engine .linuxRV a.b c ((tokenAlignLog a.b).map Observation.step) s t ∧
      MarkedAt l a t (if tokenMask .linuxRV a.b cur ≠ 0 then 660 else 650) cur wire q 2 ∧
      HasWord t 10 (tokenBase .linuxRV a.b) ∧ HasWord t 11 cur ∧ HasWord t 24 last ∧
      wordAt (bytes a t) (cell .linuxRV a.b 160) = 16 ∧
      wordAt (bytes a t) (cell .linuxRV a.b 168) = tokenBase .linuxRV a.b + 16 := by
  obtain ⟨u,r0,h0,dst,src,num,stop⟩ := tokenSetup e c h finish
  obtain ⟨w,r1,h1,dst',src',stop',count,endWord⟩ := tokenSpill e c h0 dst src num stop
  obtain ⟨t,r2,h2,out,data,kept,mem⟩ := tokenTest12 e c h1 dst' src' stop'
  refine ⟨t,?_,h2,out,data,kept,by rw [mem,count],by rw [mem,endWord]⟩
  simp only [tokenAlignLog,List.map_append]
  exact (r0.append r1).append r2

structure ByteTokenAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (cur last : Address)
    (wire v : Wire) (q : Pending) (i : Nat) : Prop where
  mark : MarkedAt l a s 688 cur wire q 2
  finish : HasWord s 24 last
  src : HasWord s 11 (relativeAddress cur i)
  dst : HasWord s 10 (relativeAddress (tokenBase .linuxRV a.b) i)
  count : HasWord s 12 (BitVec.ofNat 64 (16 - i))
  filled : TokenPrefix .linuxRV a.b (bytes a s) v i

def byteStartLog (b : Buffers) := tokenAlignLog b ++ tokenCountLog b ++ tokenTest13Log b

theorem byteStart (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkedAt l a s 630 cur wire q 2) (finish : HasWord s 24 last)
    (nz : tokenMask .linuxRV a.b cur ≠ 0) (v : Wire) :
    ∃ t, Route engine .linuxRV a.b c ((byteStartLog a.b).map Observation.step) s t ∧
      ByteTokenAt l a t cur last wire v q 0 := by
  obtain ⟨u,r0,h0,dst,src,stop,count,_⟩ := tokenAlign e c h finish
  rw [if_pos nz] at h0
  obtain ⟨w,r1,h1,dst',src',stop',num⟩ := tokenCount e c h0 dst src stop count
  obtain ⟨t,r2,h2,out,data,kept,_,keepCount⟩ := tokenTest13 e c h1 dst' src' stop'
  rw [if_pos nz] at h2
  refine ⟨t,?_,h2,kept,by simpa [relativeAddress] using data,by simpa [relativeAddress] using out,
    keepCount num,by simp [TokenPrefix]⟩
  simp only [byteStartLog,List.map_append]
  exact (r0.append r1).append r2

end Quic.TPRead.RISCV64
