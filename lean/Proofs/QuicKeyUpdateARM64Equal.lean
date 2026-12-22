import Proofs.QuicKeyUpdateARM64Schedule

namespace Quic.KeyUpdate.ARM64
open Arm64 Quic.Baseline
open Quic.ExpandLabel.ARM64 (OS)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem equal (os : OS) (base : Address) : EqualAt os base := by
  rintro s t ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨a,pre,pa⟩ := prepare e
  obtain ⟨a',pre',pa'⟩ := prepare f
  obtain ⟨cl,b,b',left,left',ab,ab'⟩ := expandPair e f g j pub pa.toReadyExpand pa'.toReadyExpand
  obtain ⟨c,d,bc,cd,rd⟩ := commitSecret e pa ab
  obtain ⟨c',d',bc',cd',rd'⟩ := commitSecret f pa' ab'
  obtain ⟨h,dh,ph,copy⟩ := again e rd
  obtain ⟨h',dh',ph',copy'⟩ := again f rd'
  obtain ⟨sv,i,i',right,right',hi,hi'⟩ := expandPair e f g j pub ph.toReadyExpand ph'.toReadyExpand
  obtain ⟨k,l,ik,kl,rl⟩ := commitSecret e ph hi
  obtain ⟨k',l',ik',kl',rl'⟩ := commitSecret f ph' hi'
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
end Quic.KeyUpdate.ARM64
