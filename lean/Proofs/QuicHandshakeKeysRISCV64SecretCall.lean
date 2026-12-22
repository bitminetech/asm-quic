import Proofs.QuicHandshakeKeysRISCV64Prepared
noncomputable section
namespace Quic.HandshakeKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HandshakeKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {rights : Native.Rights} {i : Nat} {ra : Nat} {d : Side}

structure ReadySecret (p : Placement) (base : Address) (s t : RAMMachine) (d : Side) (ra : Nat) : Prop
    extends Prepared p base s t ra where
  pc : t.regs.get? .PC = some (secretPC base)
  args : Quic.DeriveSecret.RISCV64.pointers t = derive (pointers base s) d

theorem ReadySecret.entry (r : ReadySecret p base s t d ra) (e : Entry p base s perm) (g : Grants p base s perm) :
    Quic.DeriveSecret.RISCV64.Entry p (secretPC base) t perm ∧ Quic.DeriveSecret.RISCV64.Grants p (secretPC base) t perm := by
  obtain ⟨b,grant⟩ := g.secrets t r.available d r.args
  refine ⟨⟨r.pc,b.aligned,b.extent,b.loaded,
    b.code,r.init,by rw [r.spEq];exact r.sp,by rw [show Quic.DeriveSecret.RISCV64.tls t = tls s from r.tlsEq];exact r.block,
    r.spAligned e,r.room e (by decide),r.ret e,b.layout,
    by rw [show Quic.DeriveSecret.RISCV64.tls t = tls s from r.tlsEq];exact e.inputs.tls.bound,b.outerSep,b.tlsSep,b.innerSep,
    b.unique,b.contiguous,b.controls,b.fetchRAM,
    b.readProfile,b.reads,b.stores,?_,
    b.expandAlign,b.expandSep,b.stackAlias,b.hashAlign,
    b.hashEnd,b.hashLoaded,b.hashSep,b.shaAlign,
    b.shaEnd,b.shaLoaded,b.shaSep,b.savedSep,
    b.digestSep,b.shaStack,b.lease⟩,grant⟩
  · rw [Quic.DeriveSecret.RISCV64.bottom,r.spEq,r.args]
    exact e.inputs.secrets (smaller e (n:=1632) (by decide)) d

theorem ReadySecret.visible (r : ReadySecret p base s t d ra) (q : ReadySecret p base x y d ra)
    (e : Entry p base s perm) (f : Entry p base x rights) (pub : Public p s x) :
    Quic.DeriveSecret.RISCV64.Public p t y := by
  have ⟨sp,ret⟩ := r.public q.toPrepared pub
  have ⟨_,c,block,size,_,value⟩ := pub
  refine ⟨sp,r.tlsEq.trans (block.trans q.tlsEq.symm),ret,
    (r.countEq e).trans (size.trans (q.countEq f).symm),?_⟩
  rw [r.args,q.args,samePointers pub]

theorem ReadySecret.writes (r : ReadySecret p base s t d ra) :
    Quic.DeriveSecret.RISCV64.writes p t i → extra p s i := by
  unfold Quic.DeriveSecret.RISCV64.writes Quic.DeriveSecret.RISCV64.outer Quic.DeriveSecret.RISCV64.inner
    Quic.DeriveSecret.RISCV64.extra Quic.DeriveSecret.RISCV64.bottom Quic.DeriveSecret.RISCV64.stack
  rw [r.spEq,r.args,show Quic.DeriveSecret.RISCV64.tls t = tls s from r.tlsEq]
  rintro (w|(x|y|z)|(k|out))
  · exact scope112 w
  · exact scope224 x
  · exact scope704 y
  · exact .inr (.inl z)
  · exact scope1632 k
  · cases d
    · exact .inr (.inr (.inl out))
    · exact .inr (.inr (.inr (.inl out)))

end Quic.HandshakeKeys.RISCV64
