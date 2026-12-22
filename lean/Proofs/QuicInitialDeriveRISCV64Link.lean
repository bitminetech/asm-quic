import Proofs.QuicInitialDeriveRISCV64ExtractChild
import Proofs.QuicInitialDeriveRISCV64Launch
noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HkdfExtract.RISCV64 (Loaded)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (RoutineGrant ShaCode)
open Crypto.HKDFSHA256.RISCV64 (extract)
open Native (Match)
variable {c d : CPU}

def cpu (p : Placement) (base : Address) (t : Machine) (perm : Native.Rights) : CPU :=
  ⟨routinePC base extract, Vector.ofFn fun i => (readGpr t (BitVec.ofNat 5 i.val)).getD 0,
    Arm64.Memory.ofFn (view p t).byteAt perm⟩


theorem matched (h : ForExtract p base s t) :
    Match (scope p base s t perm) t (cpu p base t perm) := by
  refine ⟨⟨h.pc,?_⟩,fun _ => rfl,⟨⟨⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩,fun _ h => h⟩,fun _ _ => rfl⟩⟩
  intro r
  obtain ⟨v,hv⟩ := Native.initialized_gpr h.held.init r
  by_cases zero : r = 0
  · subst r;rfl
  rw [CPU.reg,if_neg zero]
  simp [cpu,hv]


theorem reg1Eq (g : ForExtract p base s t) (h : Match (scope p base s t perm) t c) :
    c.reg 1 = offset base 240 := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) g.ret

theorem reg2Eq (g : ForExtract p base s t) (h : Match (scope p base s t perm) t c) :
    c.reg 2 = stack s := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) g.held.sp

theorem reg10Eq (g : ForExtract p base s t) (h : Match (scope p base s t perm) t c) :
    c.reg 10 = slot s 14 := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) g.key

theorem reg11Eq (g : ForExtract p base s t) (h : Match (scope p base s t perm) t c) :
    c.reg 11 = slot s 20 := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) g.msg

theorem reg12Eq (g : ForExtract p base s t) (h : Match (scope p base s t perm) t c) :
    c.reg 12 = slot s 34 := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) g.scratch

theorem reg13Eq (g : ForExtract p base s t) (h : Match (scope p base s t perm) t c) :
    c.reg 13 = slot s 26 := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) g.out


theorem macAt (s : RAMMachine) : atByte (bottom s) 720 = macLow s := by
  unfold bottom atByte macLow;bv_omega

theorem macStack (s : RAMMachine) : atByte (macLow s) 912 = stack s := by
  rw [← macAt,plus];exact stackAt s

theorem stackSlot (s : RAMMachine) (i : Nat) :
    atByte (macLow s) (912 + 8 * i) = slot s i := by rw [← plus,macStack];rfl

theorem localStack (e : Entry p base s perm) : Quic.HkdfExtract.Stack (macLow s) 1328 := by
  rw [← macAt]
  exact stackSlice (total e) (by decide) (by decide) (by decide)

theorem area (e : Entry p base s perm) : Extract.Area (hmacPC base) (macLow s) (slot s 26) := by
  have g := localStack e
  have eq : atByte (macLow s) 1120 = slot s 26 := stackSlot s 26
  refine ⟨g,?_,?_,eq.symm,e.shaEnd,?_⟩
  · rw [← eq]
    change (atByte (macLow s) 1120).toNat + 32 ≤ 2^64
    rw [g.index (by decide)]
    have := g.fits
    omega
  · rw [← eq];exact g.mod8 (by decide) (by decide)
  · intro a hit
    obtain ⟨i,hi,rfl⟩ := Native.offset (show Native.inside a (shaPC base) Crypto.RISCV64.image.size from hit)
    have sep : ¬within (macLow s) 1328 (offset (shaPC base) i) := by
      rw [← macAt]
      exact fun h => e.shaSep i hi (.inl (Native.owned p (inStack (total e) (by decide) _ h)))
    rw [← eq]
    exact ⟨sep,fun h => sep (inStack g (by decide) _ h)⟩

theorem grant (e : Entry p base s perm) (g : ForExtract p base s t) (r : Routine) (mem : r ∈ bodies) :
    RoutineGrant (hmacPC base) r (cpu p base t perm).mem := by
  obtain ⟨align,_,body,exec⟩ := e.routines r mem
  refine ⟨?_,align,exec _⟩
  intro i hi
  obtain ⟨value,free⟩ := body i hi
  exact (congrArg (fun b : Option (BitVec 8) => b.getD 0) (g.frame.2 _ free)).trans value

theorem shaGrant (e : Entry p base s perm) (g : ForExtract p base s t) :
    ShaCode (shaPC base) (cpu p base t perm).mem := by
  refine ⟨?_,e.shaAlign,e.shaEnd,e.imageRead _,e.textExecute _,e.imageReadOnly _⟩
  intro i hi
  exact (congrArg (fun b : Option (BitVec 8) => b.getD 0) (g.frame.2 _ (e.shaSep i hi))).trans (e.shaLoaded i hi)

theorem loaded (e : Entry p base s perm) (g : ForExtract p base s t) :
    Loaded (scope p base s t perm) (hmacPC base) (cpu p base t perm) := by
  have grant := shaGrant e g
  refine ⟨rfl,grant.loaded,grant.readonly,?_,?_⟩ <;> intro a <;>
    simp only [scope,cpu,Arm64.Memory.perm,Arm64.Memory.ofFn] <;> cases perm a <;> exact id


theorem memWord (h : Match (scope p base s t perm) t c) (a : Addr) :
    c.mem.read64 a = rd p t a := by
  rw [← readValue_eight,← h.mirror.read]
  rfl


theorem ready (e : Entry p base s perm) (g : ForExtract p base s t) :
    Extract.Prepared (hmacPC base) (macLow s) (slot s 26) (cpu p base t perm)
      salt (input (pointers base s) (count p s) (view p s).byteAt) := by
  have h := matched (perm:=perm) g
  refine ⟨area e,⟨e.stackRead _,e.stackWrite _,?_⟩,
    grant e g _ (by simp [bodies]),grant e g _ (by simp [bodies]),
    grant e g _ (by simp [bodies]),grant e g _ (by simp [bodies]),shaGrant e g,
    ?_,rfl,(reg2Eq g h).trans (macStack s).symm,(reg10Eq g h).trans (stackSlot s 14).symm,
    (reg11Eq g h).trans (stackSlot s 20).symm,(reg12Eq g h).trans (stackSlot s 34).symm,
    reg13Eq g h,by decide,?_,?_,?_,?_⟩
  · intro a ha
    rw [← stackSlot s 26] at ha
    apply e.stackWrite
    have low : Quic.HkdfExtract.Stack (macLow s) 1312 := ⟨by have := (localStack e).fits;omega,(localStack e).aligned⟩
    exact inStack low (by decide) _ ha
  · change ((cpu p base t perm).reg 1).toNat % 2 = 0
    rw [reg1Eq g h,offset,BitVec.toNat_add,BitVec.toNat_ofNat]
    have := e.aligned
    omega
  · rw [inputSize];exact e.length
  · rw [show atByte (macLow s) 1024 = slot s 14 from stackSlot s 14]
    apply Staged.encoded
    exact ⟨g.keyBytes.header.keep (fun _ _ => memWord h _),g.keyBytes.bytes⟩
  · rw [show atByte (macLow s) 1072 = slot s 20 from stackSlot s 20]
    apply Staged.encoded
    exact ⟨g.msgBytes.header.keep (fun _ _ => memWord h _),g.msgBytes.bytes⟩
  · rw [show atByte (macLow s) 1184 = slot s 34 from stackSlot s 34,memWord h]
    exact g.size

#print axioms ready
end Quic.InitialDerive.RISCV64
