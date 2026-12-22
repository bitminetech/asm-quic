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

def extractArgs (last : Bool) (p : Args) :=
  if last then finalArgs p else HandshakeKeys.initial p

variable {last : Bool}

structure ReadyExtract (p : Placement) (base : Address) (s t : RAMMachine) (last : Bool) (ra : Nat) : Prop
    extends Prepared p base s t ra where
  pc : t.regs.get? .PC = some (extractPC base)
  args : Quic.HkdfExtract.RISCV64.pointers t = extractArgs last (pointers base s)

theorem ReadyExtract.entry (r : ReadyExtract p base s t last ra) (e : Entry p base s perm) (g : Grants p base s perm) :
    Quic.HkdfExtract.RISCV64.Entry p (extractPC base) t perm := by
  have h := g.extract t r.available (by rw [r.args];cases last <;> simp [extractArgs])
  have al : (extractPC base).toNat % 4 = 0 := by
    have := e.aligned
    simp [extractPC,BitVec.toNat_sub]
    omega
  refine ⟨r.pc,al,h.extent,h.before,h.loaded,h.code,r.init,by rw [r.spEq];exact r.sp,
    ?_,?_,?_,r.spAligned e,r.room e (by decide),r.ret e,?_,
    h.unique,h.contiguous,h.controls,h.fetchRAM,h.readProfile,
    h.reads,h.stores,h.shaAlign,h.shaEnd,h.shaLoaded,
    h.shaSep,h.routines,h.lease,h.stackRead,h.stackWrite,
    h.outputWrite,h.imageRead,h.textExecute,h.imageReadOnly⟩
  · obtain ⟨v,z⟩ := r.init .x10 (by decide) (by decide) (by decide)
    simp only [Quic.HkdfExtract.RISCV64.pointers,z,Option.getD_some]
  · obtain ⟨v,z⟩ := r.init .x11 (by decide) (by decide) (by decide)
    simp only [Quic.HkdfExtract.RISCV64.pointers,z,Option.getD_some]
  · obtain ⟨v,z⟩ := r.init .x12 (by decide) (by decide) (by decide)
    simp only [Quic.HkdfExtract.RISCV64.pointers,z,Option.getD_some]
  · rw [Quic.HkdfExtract.RISCV64.bottom,r.spEq,r.args]
    have c := smaller e (n:=1312) (by decide)
    cases last
    · exact e.inputs.start c
    · exact e.inputs.finish c

theorem ReadyExtract.writes (r : ReadyExtract p base s t last ra) :
    Quic.HkdfExtract.RISCV64.writes p t i → extra p s i := by
  unfold Quic.HkdfExtract.RISCV64.writes Quic.HkdfExtract.RISCV64.bottom
  rw [r.spEq,r.args]
  rintro (w|w)
  · exact scope1312 w
  · cases last
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl w))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr w))))))

def AfterExtract (p : Placement) (base : Address) (s t u : RAMMachine) (last : Bool) (ra : Nat) :=
  Resident p base s u ∧ At p base s u ra ∧ HasWord u 10 0 ∧
    Quic.HkdfExtract.Post (stack s-1312) 1312 (extractArgs last (pointers base s)) (view p t).byteAt (view p u).byteAt

theorem ReadyExtract.finish (r : ReadyExtract p base s t last ra) (e : Entry p base s perm) {log}
    (run : Quic.HkdfExtract.RISCV64.RunTo p (extractPC base) t u perm log) (init : Native.Initialized u) :
    AfterExtract p base s t u last ra := by
  obtain ⟨_,_,_,_,_,_,⟨pc,sp,regs,ret,frame,post⟩,_⟩ := run
  have recent : Frame t u (extra p s) := frame_weaken frame (fun _ => r.writes)
  have pos : At p base s u ra :=
    ⟨pc.trans (congrArg some r.linkEq),frame_trans r.frame (frame_weaken recent (fun _ w => .inr w))⟩
  rw [Quic.HkdfExtract.RISCV64.bottom,r.spEq,r.args] at post
  refine ⟨r.resume e sp regs init recent ?_,pos,ret,post⟩
  intro a f w
  apply post.2 _ (fun x => f (smaller e (n:=1312) (by decide) a x))
  cases last
  · change ¬within (tls s+88) 32 a
    intro busy
    apply w
    left;left;right
    change within (tls s+88) 96 a
    unfold within at *
    omega
  · exact fun x => w (.inr x)

theorem extractPair (e : Entry p base s perm) (f : Entry p base x rights)
    (g : Grants p base s perm) (j : Grants p base x rights) (pub : Public p s x)
    (r : ReadyExtract p base s t last ra) (q : ReadyExtract p base x y last ra) :
    ∃ log u v, Extract p base t u perm log ∧ Extract p base y v rights log ∧
      AfterExtract p base s t u last ra ∧ AfterExtract p base x y v last ra := by
  have l := r.entry e g
  have m := q.entry f j
  have ⟨sp,ret⟩ := r.public q.toPrepared pub
  have same : Quic.HkdfExtract.RISCV64.Public p t y :=
    ⟨sp,by rw [r.args,q.args,samePointers pub],ret⟩
  obtain ⟨log,⟨u,w,wi⟩,⟨v,z,zi⟩⟩ := Quic.HkdfExtract.RISCV64.equalInitialized p (extractPC base) t y perm rights l m same
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w wi,q.finish f z zi⟩

end Quic.HandshakeKeys.RISCV64
