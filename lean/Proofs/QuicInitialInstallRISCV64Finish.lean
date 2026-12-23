import Proofs.QuicInitialInstallRISCV64Log
noncomputable section
namespace Quic.InitialInstall.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HkdfExtract (plus)

open Quic.InstallKeys (Direction)
open Quic.InstallKeys.RISCV64 (wordRead)
variable {d : Direction} {done : List UInt8}


theorem complete (e : Entry p base s perm) (copies : CopyResources p base s)
    (pre : Path base s (launchLog base s) t) (issued : Issued p base s t)
    (childOK : Quic.InitialDerive.RISCV64.Entry p (childPC base) t perm ∧ Quic.InitialDerive.RISCV64.Grants p (childPC base) t perm)
    {log} (derive : Quic.InitialDerive.RISCV64.RunTo p (childPC base) t u perm log) :
    Run p base s perm (trace p base s log) := by
  have start := ready issued e derive
  obtain ⟨_,p1,a1,h1,v1⟩ := initial e start
  obtain ⟨_,p2,h2⟩ := rxChoose e a1 h1 v1
  obtain ⟨_,p3,h3⟩ := h2.rxCount e (by decide)
  obtain ⟨rxIn,p4,h4,_⟩ := rxDispatch h3 e
  have rxPath := p1.trans (p2.trans (p3.trans p4))
  obtain ⟨rxOut,rxCopy,rxSize,pc1,first⟩ := h4.run e copies (.inl ⟨rfl,rfl⟩) rfl
  have size : (appended p base s [] .rx).length = 48 := by
    change ([] ++ material (input (pointers base s) (count p s) (view p s).byteAt) .rx).length = _
    rw [List.nil_append];exact Quic.InitialDerive.keysSize _ _
  have fit : (appended p base s [] .rx).length ≤ 96 := by omega
  have pos : 272 + (appended p base s [] .rx).length = Direction.tx.start := by rw [size];rfl
  obtain ⟨_,p0,h0,c0,_⟩ := rxReload e first pc1
  obtain ⟨_,p1,a1,h1,v1⟩ := reread e c0 h0 fit
  obtain ⟨_,p2,h2⟩ := txChoose e a1 h1 v1
  obtain ⟨_,p3,h3⟩ := h2.txCount e fit
  obtain ⟨txIn,p4,h4,_⟩ := txDispatch h3 e
  have txPath := p0.trans (p1.trans (p2.trans (p3.trans p4)))
  obtain ⟨txOut,txCopy,txSize,pc2,second⟩ := h4.run e copies (.inr ⟨rfl,rfl⟩) pos
  obtain ⟨_,reload,held,pc,result⟩ := txReload e second pc2
  change Held p base s _ (([] ++ material (input (pointers base s) (count p s) (view p s).byteAt) .rx) ++
    material (input (pointers base s) (count p s) (view p s).byteAt) .tx) at held
  rw [List.nil_append] at held
  obtain ⟨_,flags,back,post⟩ := flagPath e held pc result
  obtain ⟨out,restore,ret,spOut,nv,rv,mem,frame⟩ := restorePath e back
  have route : Route p base s out perm (trace p base s log) := by
    exact ⟨t,u,rxIn,rxOut,txIn,txOut,pre,rfl,childOK,derive,rxPath,rxBound p base s,
      rxCopy,rxSize,txPath,txBound p base s,txCopy,txSize,
      reload.trans (flags.trans restore),rfl⟩
  refine ⟨out,route,ret,spOut,nv,frame,_,rv,?_⟩
  unfold view at post ⊢
  rw [mem];exact post

#print axioms complete
end Quic.InitialInstall.RISCV64
