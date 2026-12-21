import Proofs.QuicOnAckRISCV64GrowthSpan

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt}

open Quic.Baseline (Region)

variable {origin : RAMMachine}

theorem growthPreserved (a : Invocation) (s : RAMMachine) (j : Register)
    (pc : j ≠ .PC) (np : j ≠ .nextPC) (flag : j ≠ .x13) :
    (growthBody a s).regs.get? j = s.regs.get? j := by
  unfold growthBody CCAckedRFC.RISCV64.continued CCAckedRFC.RISCV64.loaded
  simp only [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ np,read_put_other _ _ _ _ flag]

theorem GrowthImage.alignedSite (z : GrowthImage a) (i : Nat) (even : i % 2 = 0) :
    Sail.BitVec.access (a.b.child .growth + BitVec.ofNat 64 i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have := z.aligned
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

def AtGrowth.newReno (h : AtGrowth (origin := origin) a m slots row s)
    (e : Loaded l a) (z : GrowthImage a) : CCAcked.RISCV64.Context := by
  have g := e.geometry
  have fr := h.frame.platform
  have live := e.live _ fr
  have valid := subvalid z.valid z.bodySpan
  have mode : ∀ t, ControlsAgree (growthBody a s) t → ∃ m, (translationMode .User).run t = .ok m t := by
    intro t ctrl
    obtain ⟨_,md,_,_,run⟩ := e.translation t (fun j out => by
      have clear : ¬ ScratchRegister j := fun tmp => out (.inl (.inl tmp))
      have keep := growthPreserved a s j (fun eq => clear (.inl eq))
        (fun eq => clear (.inr (.inl eq))) (by intro eq;subst j;exact clear (by simp [ScratchRegister]))
      exact (fr.regs _ out).trans (keep.symm.trans (ctrl j clear)))
    exact ⟨md,run⟩
  refine {
    p := growthCall a s
    map := mapping a s
    footprint := z.footprint
    physicalWindow := a.physical (growthPtr a.b)
    physicalRead := a.physical
    windowBacking := by simp [growthCall,CCAcked.windowOffset]
    pc := read_put _ _ _
    cc := (growthPreserved a s .x10 (by decide) (by decide) (by decide)).trans h.args.conn
    sent := (growthPreserved a s .x11 (by decide) (by decide) (by decide)).trans h.args.sent
    sizeReg := (growthPreserved a s .x12 (by decide) (by decide) (by decide)).trans h.args.size
    sp := (growthPreserved a s .x2 (by decide) (by decide) (by decide)).trans h.sp
    ra := (growthPreserved a s .x1 (by decide) (by decide) (by decide)).trans h.link
    stack := g.nested_aligned
    target := ?_
    misa := (growthPreserved a s .misa (by decide) (by decide) (by decide)).trans live.1
    supervisor := (growthPreserved a s .senvcfg (by decide) (by decide) (by decide)).trans live.2.1
    machine := (growthPreserved a s .menvcfg (by decide) (by decide) (by decide)).trans live.2.2.1
    privilege := (growthPreserved a s .cur_privilege (by decide) (by decide) (by decide)).trans live.2.2.2.1
    mstatus := by
      obtain ⟨status,_,value,mprv,_⟩ := e.translation _ fr.regs
      exact ⟨status,(growthPreserved a s .mstatus (by decide) (by decide) (by decide)).trans value,mprv⟩
    mode := mode
    stateExtent := g.growthState
    sentExtent := g.growthSent
    sizeExtent := g.growthSize
    codeExtent := valid
    separateCode := g.growthApart valid (fun _ hit => (z.fixed _ (submem z.bodySpan hit)).1)
    separateSent := g.growthStack (g.frameWord (off := 120) (by decide) (by decide))
    separateSize := g.growthStack (g.frameWord (off := 128) (by decide) (by decide))
    codeAligned := ?_
    fetch := z.fetch s fr
    load := z.load s fr
    store := by
      intro t protectedMem
      change OrdinaryWordWrite t (growthPtr a.b + (0 : Address)) (a.physical (growthPtr a.b))
      rw [show growthPtr a.b + (0 : Address) = growthPtr a.b by bv_omega]
      exact z.store s fr t protectedMem
    physicalSeparate := z.reserve
  }
  · change Sail.BitVec.access (resume a.b .grow) 0 = 0#1
    rw [resume,e.located.entry]
    exact address_aligned e _ (by decide)
  intro i hi
  have ok : CCAcked.RISCV64.offsets.all (fun j => j%2 == 0) = true := by decide
  have even := beq_iff_eq.mp (List.all_eq_true.mp ok i hi)
  change Sail.BitVec.access (a.b.child .growth + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) 0 = 0#1
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact z.alignedSite _ (by omega)

def AtGrowth.context (h : AtGrowth (origin := origin) a m slots row s)
    (e : Loaded l a) (z : GrowthImage a) : CCAckedRFC.RISCV64.Context := by
  have g := e.geometry
  refine ⟨h.newReno e z,s,a.b.child .growth,underusedPtr .linuxRV a.b,
    a.physical (underusedPtr .linuxRV a.b),rfl,rfl,h.pc,h.args.flag,z.valid,
    g.growthApart (subvalid z.valid z.gateSpan) (fun _ hit => (z.fixed _ (submem z.gateSpan hit)).1),
    g.growthUnderused,g.growthStack (g.frameWord (off := 144) (by decide) (by decide)),
    z.flag s h.frame.platform,?_,z.gate s h.frame.platform⟩
  intro i hi
  apply z.alignedSite
  simp only [CCAckedRFC.RISCV64.offsets,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> decide

theorem AtGrowth.entry (h : AtGrowth (origin := origin) a m slots row s)
    (e : Loaded l a) (z : GrowthImage a) :
    CCAckedRFC.RISCV64.LoadedEntry (a.calls (Call.grow.index .linuxRV)) (h.context e z) :=
  ⟨Call.grow.target e.located,z.aligned,h.linked e,resume_eq e .grow⟩

end Quic.OnAck.RISCV64
