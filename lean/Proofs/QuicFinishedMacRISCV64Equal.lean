import Proofs.QuicFinishedMacRISCV64Finish

noncomputable section
namespace Quic.FinishedMac.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



theorem visibleTrace (h : Public p s t) (expand pre sha post mac) :
    trace base s expand pre sha post mac = trace base t expand pre sha post mac := by
  simp only [trace,front,initLog,saveLog,transferLog,countLog,copyLog,launchLog,
    slot,stack,h.1,h.2.2.2.1]

theorem equal (base : Address) : EqualAt base := by
  rintro p s t l r ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨a,first,ha⟩ := start e
  obtain ⟨a',first',ha'⟩ := start f
  obtain ⟨expand,b,b',run,run',res,res'⟩ := expandPair e f g j pub ha ha'
  obtain ⟨c,setup,hc⟩ := enterHash e res
  obtain ⟨c',setup',hc'⟩ := enterHash f res'
  obtain ⟨pre,sha,post,d,d',hash,hash',out,out'⟩ := hashPair e f g j pub hc hc'
  obtain ⟨x,y,z,transfer,copy,pack,h⟩ := tailRun e g out
  obtain ⟨x',y',z',transfer',copy',pack',h'⟩ := tailRun f j out'
  obtain ⟨mac,left,inner⟩ := compose e g first run setup hc hash transfer copy pack h
  obtain ⟨mac',right,inner'⟩ := compose f j first' run' setup' hc' hash' transfer' copy' pack' h'
  have same : mac = mac' := by
    have call := ready e h
    have addr : macLow s = macLow t := by rw [macLow,macLow,pub.1]
    rw [addr,pub.2.2.1] at call
    have link := (reg1Eq h (matched (perm:=l) h)).trans (reg1Eq h' (matched (perm:=r) h')).symm
    exact Direct.public_log call (ready f h') link inner inner'
  refine ⟨_,left,?_⟩
  rw [visibleTrace pub,same]
  exact right

#print axioms equal

end Quic.FinishedMac.RISCV64
