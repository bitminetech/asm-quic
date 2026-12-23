import Proofs.QuicExpandLabelX86If
import Proofs.QuicInitialInstallX86Log
namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within inside plus Delta)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


open Quic.InstallKeys (Direction)
open Quic.InstallKeys.X86_64 (wordRead)
variable {d : Direction} {done : List UInt8}


theorem complete (e : Entry os base s) (copies : CopyCode base s)
    (pre : Path base s (launchLog base s) t) (issued : Issued base s t)
    (childOK : Quic.InitialDerive.X86_64.Entry os (childPC base) t ∧ Quic.InitialDerive.X86_64.Grants os (childPC base) t)
    {log} (derive : Quic.InitialDerive.X86_64.RunTo os (childPC base) t u log) :
    Run os base s (trace base s log) := by
  have start := ready issued e derive
  have aligned (d : Direction) : Quic.SendVN.alignedPair (target base s d) (source base s d) :=
    ⟨e.buffers.aligned e.connAligned _,keyAligned (i:=1968) e.stack (by decide) (by decide) _ _⟩
  obtain ⟨_,p1,h1⟩ := rxSelect e start
  obtain ⟨_,p2,h2,_⟩ := rxAlign h1 e (aligned .rx)
  obtain ⟨rxIn,p3,h3⟩ := h2.rxPush e (by decide) copies.target
  have rxPath := p1.trans (p2.trans p3)
  obtain ⟨rxOut,rxCopy,pc1,sp1,first⟩ := h3.run e copies (by decide) rfl
  have size : (next base s [] .rx).length = 48 := by
    change ([] ++ material (input (pointers base s) (count s) s.mem.read) .rx).length = _
    rw [List.nil_append];exact Quic.InitialDerive.keysSize _ _
  have fit : (next base s [] .rx).length ≤ 96 := by omega
  have pos : 272 + (next base s [] .rx).length = Direction.tx.start := by rw [size];rfl
  obtain ⟨_,p0,h0,c0,s0⟩ := rxReload e first pc1 sp1
  obtain ⟨_,p1,h1⟩ := txSelect e h0 fit c0 s0
  obtain ⟨_,p2,h2,_⟩ := txAlign h1 e (aligned .tx)
  obtain ⟨txIn,p3,h3⟩ := h2.txPush e fit copies.target
  have txPath := p0.trans (p1.trans (p2.trans p3))
  obtain ⟨txOut,txCopy,pc2,sp2,second⟩ := h3.run e copies (by decide) pos
  obtain ⟨_,reload,held,pc,sp⟩ := txReload e second pc2 sp2
  change Held base s _ (([] ++ material (input (pointers base s) (count s) s.mem.read) .rx) ++
    material (input (pointers base s) (count s) s.mem.read) .tx) at held
  rw [List.nil_append] at held
  obtain ⟨_,flags,back,df,post⟩ := flagPath e held pc sp
  obtain ⟨out,restore,mem,spOut,ret,live,nv,_,dir⟩ := restorePath e back
  have route : Route os base s out (trace base s log) := by
    exact ⟨t,u,rxIn,rxOut,txIn,txOut,pre,rfl,childOK,derive,rxPath,rxBound base s,
      rxCopy,copyBound base s .rx,txPath,txBound base s,txCopy,copyBound base s .tx,
      reload.trans (flags.trans restore),rfl⟩
  refine ⟨out,route,live,ret,spOut,nv,dir.trans df,?_⟩
  rw [mem];exact post

#print axioms complete
end Quic.InitialInstall.X86_64
