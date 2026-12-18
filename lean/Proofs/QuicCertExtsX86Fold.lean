import Proofs.QuicCertExtsX86Bits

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


theorem lessWord (a b : Address) (f : Flags) :
    Cc.b.eval (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]

variable {pos width stop n cursor : Nat} {prev v : UInt8} {acc : Address}

def foldLog (b : Buffers) : List Event :=
  [⟨b.entry + 367,4,[]⟩,
   ⟨b.entry + 371,3,[]⟩,
   ⟨b.entry + 374,3,[]⟩,
   ⟨b.entry + 377,3,[]⟩,
   ⟨b.entry + 380,3,[]⟩,
   ⟨b.entry + 383,2,[]⟩]

theorem foldScope (e : Loaded load a) :
    Scoped os.profile a.b (foldLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 367) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 371) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 374) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 377) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 380) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 383) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem foldByte (e : Loaded load a) (c : Fetched a s 367 pos width stop n cursor prev acc v)
    (room : cursor < pos+width) (fit : pos+width < 2^64) :
    ∃ t, Runs a (foldLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Folding a t (if cursor+1 < pos+width then 341 else 385)
        pos width stop n (cursor+1) v (pushByte acc v) := by
  have d := c.folding
  have h := d.measured.ready.active
  have cond : decide ((BitVec.ofNat 64 (cursor+1)).toNat < (BitVec.ofNat 64 (pos+width)).toNat) =
      decide (cursor+1 < pos+width) := by
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,
      Nat.mod_eq_of_lt (by omega : cursor+1 < 2^64)]
  have p := h.atPC
  let u88 := op48c1e208 s
  have r87 := site87 e p
  have p88 : At a u88 371 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u89 := op4c09d2 u88
  have r88 := site88 e p88
  have p89 : At a u89 374 := by
    refine ⟨?_,p88.live,p88.frame⟩
    change u88.rip + 3 = _
    rw [p88.pc,BitVec.add_assoc]
    rfl
  let u90 := op4c89d1 u89
  have r89 := site89 e p89
  have p90 : At a u90 377 := by
    refine ⟨?_,p89.live,p89.frame⟩
    change u89.rip + 3 = _
    rw [p89.pc,BitVec.add_assoc]
    rfl
  let u91 := op48ffc0 u90
  have r90 := site90 e p90
  have p91 : At a u91 380 := by
    refine ⟨?_,p90.live,p90.frame⟩
    change u90.rip + 3 = _
    rw [p90.pc,BitVec.add_assoc]
    rfl
  let u92 := op4839e8 u91
  have r91 := site91 e p91
  have p92 : At a u92 383 := by
    refine ⟨?_,p91.live,p91.frame⟩
    change u91.rip + 3 = _
    rw [p91.pc,BitVec.add_assoc]
    rfl
  have q := site92 e p92
  have idx : s.regs.rax + 1 = BitVec.ofNat 64 (cursor+1) := by
    rw [d.index,BitVec.ofNat_add];rfl
  have flag : Cc.b.eval u92.flags = decide (cursor+1 < pos+width) := by
    change Cc.b.eval (Flags.sub .q (s.regs.rax+1) s.regs.rbp u91.flags) = _
    rw [lessWord,idx,d.measured.ready.pos];exact cond
  let dest := a.b.entry + BitVec.ofNat 64 (if cursor+1 < pos+width then 341 else 385)
  let u := {u92 with rip := dest}
  have jump : op72d4 u92 = u := by
    unfold op72d4 u dest
    rw [flag,p92.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 383#64 + 2 + (-44) = a.b.entry + BitVec.ofNat 64 341 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 341 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r87.append (r88.append (r89.append (r90.append (r91.append (q)))))
  simp only [observe,p.pc,p88.pc,p89.pc,p90.pc,p91.pc,p92.pc,List.cons_append,List.nil_append] at path
  have live : Live a u (if cursor+1 < pos+width then 341 else 385) :=
    ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  refine ⟨u,path,rfl,⟨⟨live,d.measured.ready.base,d.measured.ready.pos,d.measured.ready.stop,d.measured.ready.table⟩,d.measured.limit,d.measured.first,d.measured.widthWord⟩,idx,c.octet,?_,d.firstReg,d.sizeReg⟩
  change (s.regs.rdx <<< 8 ||| s.regs.r10) = _
  rw [d.packedWord,c.octet];rfl

end Quic.CertExts.X86_64
