import Proofs.QuicUnprotectRISCV64Mask

noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}





open Quic.InstallKeys.RISCV64 (wordRead)

open Quic.CrxTouches.Registered (read64)
open Quic.MaskHeader.RISCV64 (fixedTrace)

open Quic.MaskHeader.RISCV64 (Context modifiedRegister ambientState resultWord)

structure Unmasked (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 276
  sp : HasWord t 2 (stack s)
  packet : HasWord t 18 (buf s)
  off : HasWord t 19 (pn s)
  scratch : HasWord t 22 (work s)
  slots : Slots p s t
  data : Scattering (bottom s) 1824 (pointers s) (view p s).byteAt (view p t).byteAt 0

theorem maskFrame (e : Entry p base s perm)
    (reg : ∀ r, ¬ modifiedRegister r → u.regs.get? r = t.regs.get? r)
    (env : ambientState u = ambientState t)
    (mem : u.mem = (patchWord t (p.physical (pointers s).hp.sample) v).mem) :
    Frame t u (writes p s) := by
  refine ⟨⟨?_,congrArg Prod.fst env,congrArg (fun x => x.2.1) env,
    congrArg (fun x => x.2.2.1) env,congrArg (fun x => x.2.2.2) env,?_⟩,?_⟩
  · intro r clean
    apply reg
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> contradiction
  · intro i hi
    rw [mem]
    exact RetainsRAM.patchList t (p.physical (pointers s).hp.sample) (List.range 8)
      (fun i => (v >>> (8 * i)).setWidth 8) i hi
  · intro i free
    rw [mem]
    apply patch_outside t _ 8 v
    intro j hj eq
    have own := writeScoped p (headGrant e) hj
    rw [e.contiguous _ _ (headGrant e) j hj] at own
    exact free (eq.symm ▸ own)

theorem maskView (p : Placement)
    (mem : u.mem = (patchWord t (p.physical a) v).mem) :
    (view p u).byteAt = (view p (store p t next a 8 v)).byteAt := by
  change (fun b => (u.mem[(p.physical b).toNat]?).getD 0) = _
  rw [mem]
  rfl

theorem afterMask (e : Entry p base s perm) (g : MaskCode p base s) (h : Filling p base s t 272 4) :
    ∃ a u upper status mode, let c := maskContext p base s a upper status mode
      Path base t [quiet base 272] a ∧ Quic.MaskHeader.RISCV64.Entry c ∧
      (Quic.MaskHeader.RISCV64.run Quic.MaskHeader.RISCV64.sites.length).run a =
        .ok (some (fixedTrace c)) u ∧ Unmasked p base s u := by
  obtain ⟨a,path,r⟩ := maskCall e h
  obtain ⟨upper,status,mode,entry⟩ := bindMask e g r
  let c := maskContext p base s a upper status mode
  obtain ⟨u,exec,mem,⟨pc,_,regs,_⟩,env⟩ := Quic.MaskHeader.RISCV64.contractAmbient c entry
  have frame := maskFrame (t:=a) (u:=u) (v:=resultWord c) e regs env mem
  have viewEq := maskView (t:=a) (u:=u) (a:=(pointers s).hp.sample) (v:=resultWord c) (next:=0) p mem
  have same : ∀ b, ¬within (pointers s).hp.sample 8 b → (view p u).byteAt b = (view p a).byteAt b := by
    rw [viewEq]
    exact writeOutside e (headGrant e) e.buffers.headBound _
  refine ⟨a,u,upper,status,mode,path,entry,exec,⟨pc,frame_trans r.frame frame⟩,
    (regs .x2 (by simp [modifiedRegister])).trans r.sp,
    (regs .x18 (by simp [modifiedRegister])).trans r.packet,
    (regs .x19 (by simp [modifiedRegister])).trans r.off,
    (regs .x22 (by simp [modifiedRegister])).trans r.scratch,
    Sampled.slotsKept e r.slots (fun b off => same b (by unfold within at *;omega)),
    r.data.returned ?_ same⟩
  rw [viewEq,wordValue e (headGrant e)]
  unfold resultWord
  rw [wordRead,wordRead,wordRead];rfl

#print axioms afterMask
end Quic.Unprotect.RISCV64
