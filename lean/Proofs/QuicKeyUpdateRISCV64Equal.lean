import Proofs.QuicKeyUpdateRISCV64Schedule
noncomputable section
namespace Quic.KeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {off : Nat}


theorem equal (base : Address) : EqualAt base := by
  rintro p s t ra rb ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨a,pre,pa⟩ := prepare e g
  obtain ⟨a',pre',pa'⟩ := prepare f j
  obtain ⟨cl,b,b',left,left',ab,ab'⟩ := expandPair e f g j pub pa.toReadyExpand pa'.toReadyExpand
  obtain ⟨c,d,bc,cd,rd⟩ := commitSecret e g pa ab
  obtain ⟨c',d',bc',cd',rd'⟩ := commitSecret f j pa' ab'
  obtain ⟨h,dh,ph,copy⟩ := again e rd
  obtain ⟨h',dh',ph',copy'⟩ := again f rd'
  obtain ⟨sv,i,i',right,right',hi,hi'⟩ := expandPair e f g j pub ph.toReadyExpand ph'.toReadyExpand
  obtain ⟨k,l,ik,kl,rl⟩ := commitSecret e g ph hi
  obtain ⟨k',l',ik',kl',rl'⟩ := commitSecret f j ph' hi'
  obtain ⟨m,lm,pm⟩ := selectTx e rl
  obtain ⟨m',lm',pm'⟩ := selectTx f rl'
  obtain ⟨tx,n,n',sent,sent',mn,mn'⟩ := txPair e f g j pub pm pm'
  obtain ⟨u,nu,pu⟩ := refresh e lm mn
  obtain ⟨u',nu',pu'⟩ := refresh f lm' mn'
  obtain ⟨rx,v,v',recv,recv',uv,uv'⟩ := nextPair e f g j pub pu pu'
  refine ⟨_,complete e pre left ab bc cd dh copy right hi ik kl rl lm sent mn nu recv uv,?_⟩
  rw [common pub]
  exact complete f pre' left' ab' bc' cd' dh' copy' right' hi' ik' kl' rl' lm' sent' mn' nu' recv' uv'

#print axioms equal

end Quic.KeyUpdate.RISCV64
