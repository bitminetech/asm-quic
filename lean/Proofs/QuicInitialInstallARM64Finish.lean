import Proofs.QuicSendVNAlign
import Proofs.QuicInitialInstallARM64Log
namespace Quic.InitialInstall.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}



open Quic.InstallKeys (Direction)
open Quic.InstallKeys.ARM64 (wordRead)
variable {d : Direction} {done : List UInt8}


theorem complete (e : Entry os base s) (copies : CopyCode base s)
    (pre : Path (win os) base s (launchLog base s) t) (issued : Issued base s t)
    (childOK : Quic.InitialDerive.ARM64.Entry os (childPC base) t ∧ Quic.InitialDerive.ARM64.Grants os (childPC base) t)
    {log} (derive : Quic.InitialDerive.ARM64.RunTo os (childPC base) t u log) :
    Run os base s (trace base s log) := by
  have start := ready issued e childOK.1 derive
  have aligned (d : Direction) : Quic.SendVN.alignedPair (target base s d) (source base s d) :=
    ⟨e.buffers.aligned e.connAligned _,keyAligned (i:=1904) e.stack (by decide) (by decide) _ _⟩
  obtain ⟨_,p1,h1⟩ := rxSelect e start
  obtain ⟨_,p2,h2⟩ := h1.rxStage e (by decide)
  obtain ⟨_,p3,h3,_⟩ := rxBranch e h2 ((Quic.SendVN.pairZero _ _).mpr (aligned .rx))
  obtain ⟨rxIn,p4,h4,_⟩ := h3.rxStart e
  have rxPath := p1.trans (p2.trans (p3.trans p4))
  obtain ⟨rxOut,rxCopy,pc1,first⟩ := h4.run e copies rfl
  have size : (next base s [] .rx).length = 48 := by
    change ([] ++ material (input (pointers base s) (count s) s.mem.read8) .rx).length = _
    rw [List.nil_append];exact Quic.InitialDerive.keysSize _ _
  have fit : (next base s [] .rx).length ≤ 96 := by omega
  have pos : 272 + (next base s [] .rx).length = Direction.tx.start := by rw [size];rfl
  obtain ⟨_,p0,h0,c0⟩ := rxReload e first pc1
  obtain ⟨_,p1,h1⟩ := txSelect e h0 c0 fit
  obtain ⟨_,p2,h2⟩ := h1.txStage e fit
  obtain ⟨_,p3,h3,_⟩ := txBranch e h2 ((Quic.SendVN.pairZero _ _).mpr (aligned .tx))
  obtain ⟨txIn,p4,h4,_⟩ := h3.txStart e
  have txPath := p0.trans (p1.trans (p2.trans (p3.trans p4)))
  obtain ⟨txOut,txCopy,pc2,second⟩ := h4.run e copies pos
  obtain ⟨_,reload,held,pc⟩ := txReload e second pc2
  change Held base s _ (([] ++ material (input (pointers base s) (count s) s.mem.read8) .rx) ++
    material (input (pointers base s) (count s) s.mem.read8) .tx) at held
  rw [List.nil_append] at held
  obtain ⟨_,flags,back,post⟩ := flagPath e held pc
  obtain ⟨out,restore,mem,spOut,ret,live,_,nv⟩ := restorePath e back
  have route : Route os base s out (trace base s log) := by
    exact ⟨t,u,rxIn,rxOut,txIn,txOut,pre,rfl,childOK,derive,rxPath,rxBound base s,
      rxCopy,copyBound base s .rx,txPath,txBound base s,txCopy,copyBound base s .tx,
      reload.trans (flags.trans restore),rfl⟩
  refine ⟨out,route,live,ret,spOut,nv,?_⟩
  rw [mem];exact post

#print axioms complete
end Quic.InitialInstall.ARM64
