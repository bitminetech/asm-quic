import Proofs.QuicCertExtsX86SetFlag

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



open EthLib.Serialization

variable {d : Target} {i tag first last : Nat} {critical : Bool}

theorem criticalTest (m : Mem) (addr : Address) (f : Flags) :
    Cc.ne.eval (Flags.sub .b (m.readSize .b addr) (Value.trunc .b (-1)) f) =
      decide (UInt8.ofBitVec (m.read addr) ≠ 255) := by
  simp [Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,
    Mem.readSize,Mem.readN,Size.bytes]
  generalize m.read addr = x
  revert x
  decide +kernel

def checkSizeLog (b : Buffers) : List Event :=
  [⟨b.entry + 549,3,[]⟩,
   ⟨b.entry + 552,3,[]⟩,
   ⟨b.entry + 555,4,[]⟩,
   ⟨b.entry + 559,6,[]⟩]

theorem checkSizeScope (e : Loaded load a) :
    Scoped os.profile a.b (checkSizeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 549) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 552) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 555) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 559) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkSize (e : Loaded load a) {n : Nat}
    (c : Pending a s 549 d i false) (vals : Values s tag first (first+n))
    (small : n ≤ 2048) :
    ∃ t, Runs a (checkSizeLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Pending a t (if n ≠ 1 then 864 else 565) d i false ∧ Values t tag first (first+n) := by
  have b := c.ready
  have h := b.active
  have compare : (BitVec.ofNat 64 n ≠ 1#64) ↔ n ≠ 1 :=
    not_congr (natWord (j := 1) (by omega) (by decide))
  have p := h.atPC
  let u134 := op4c89c8 s
  have r133 := site133 e p
  have p134 : At a u134 552 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u135 := op4c29c0 u134
  have r134 := site134 e p134
  have p135 : At a u135 555 := by
    refine ⟨?_,p134.live,p134.frame⟩
    change u134.rip + 3 = _
    rw [p134.pc,BitVec.add_assoc]
    rfl
  let u136 := op4883f801 u135
  have r135 := site135 e p135
  have p136 : At a u136 559 := by
    refine ⟨?_,p135.live,p135.frame⟩
    change u135.rip + 4 = _
    rw [p135.pc,BitVec.add_assoc]
    rfl
  have q := site136 e p136
  have flag : Cc.ne.eval u136.flags = decide (n ≠ 1) := by
    unfold u136 op4883f801
    dsimp only
    rw [different]
    change decide (s.regs.r9-s.regs.r8 ≠ 1#64) = _
    rw [vals.lastWord,vals.firstWord,spanSubtract]
    exact decide_eq_decide.mpr compare
  let dest := a.b.entry + BitVec.ofNat 64 (if n ≠ 1 then 864 else 565)
  let u := {u136 with rip := dest}
  have jump : op0f852b010000 u136 = u := by
    unfold op0f852b010000 u dest
    rw [flag,p136.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 559#64 + 6 + 299 = a.b.entry + BitVec.ofNat 64 864 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 864 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r133.append (r134.append (r135.append (q)))
  simp only [observe,p.pc,p134.pc,p135.pc,p136.pc,List.cons_append,List.nil_append] at path
  have live : Live a u (if n ≠ 1 then 864 else 565) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  exact ⟨u,path,rfl,⟨⟨live,b.base,b.pos,b.stop,b.table⟩,c.limit,c.first,c.widthWord,c.packedWord,c.criticalWord⟩,vals.tagWord,vals.firstWord,vals.lastWord⟩

def checkFFLog (b : Buffers) (first : Nat) : List Event :=
  [⟨b.entry + 565,5,[(.read,inputAt b first,1)]⟩,
   ⟨b.entry + 570,6,[]⟩]

theorem checkFFScope (e : Loaded load a) {first : Nat} (fit : first < a.b.extent) :
    Scoped os.profile a.b (checkFFLog a.b first) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 565) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b first,1) from .inr (.inl (g.windowRead fit))))) ?_
  refine Scoped.cons (g.observed (d := 570) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkFF (e : Loaded load a) {v : UInt8}
    (c : Pending a s 565 d i false) (vals : Values s tag first last)
    (sample : Sample a.b (original a) first v) :
    ∃ t, Runs a (checkFFLog a.b first) s t ∧ bytes t.mem = bytes s.mem ∧
      Pending a t (if v ≠ 255 then 864 else 576) d i false ∧ Values t tag first last := by
  have b := c.ready
  have h := b.active
  have p := h.atPC
  have ptr : s.regs.rbx+s.regs.r8 = inputAt a.b first := by
    rw [b.base,vals.firstWord];rfl
  let u138 := op42803c03ff s
  have r137 := site137 e p
  have p138 : At a u138 570 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site138 e p138
  have flag : Cc.ne.eval u138.flags = decide (v ≠ 255) := by
    change Cc.ne.eval (Flags.sub .b (s.mem.readSize .b (s.regs.rbx+s.regs.r8))
      (Value.trunc .b (-1)) s.flags) = _
    rw [ptr,criticalTest,sourceByte e sample h.bank]
  let dest := a.b.entry + BitVec.ofNat 64 (if v ≠ 255 then 864 else 576)
  let u := {u138 with rip := dest}
  have jump : op0f8520010000 u138 = u := by
    unfold op0f8520010000 u dest
    rw [flag,p138.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 570#64 + 6 + 288 = a.b.entry + BitVec.ofNat 64 864 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 864 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r137.append (q)
  simp only [observe,p.pc,p138.pc,List.cons_append,List.nil_append] at path
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,Scale.toVal,
    show ∀ x : Address, x * 1 = x from fun _ => BitVec.mul_one _,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,ptr] at path
  have live : Live a u (if v ≠ 255 then 864 else 576) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  exact ⟨u,path,rfl,⟨⟨live,b.base,b.pos,b.stop,b.table⟩,c.limit,c.first,c.widthWord,c.packedWord,c.criticalWord⟩,vals.tagWord,vals.firstWord,vals.lastWord⟩

end Quic.CertExts.X86_64
