import Proofs.QuicStateSizeX86Words

namespace Quic.StateSize.X86_64
open X86 Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Layout.Registered (Observation)
open Quic.Layout.X86_64 (OS byteAt nonvolatile ambient)
open Quic.StateSize.Registered hiding Operand
open Quic.StreamDropRx.Registered (readsImage)
open Quic.HeapFree.X86_64 (addr)
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)
open Quic.StreamDropRx.X86_64 (MemoryFrame address_inside)
open Quic.HeapAlloc.Registered (offset_nat)
variable {os : OS} {l : Load os.profile} {a : Invocation os}
theorem siteLengths (e : Entry os l a)
    {site : Quic.Layout.Registered.Incoming}
    (mem : site ∈ Quic.Layout.Registered.incoming os.profile)
    (pos : a.child.linkedCall = Quic.Layout.Registered.linkedEntry os.profile + BitVec.ofNat 64 site.offset) :
    site.setup.length = 40 ∧ (site.setup ++ site.call ++ site.continuation).length = 48 := by
  rw [e.dispatch.nested,e.dispatch.symbol] at pos
  cases os <;> simp only [OS.profile,Quic.Layout.Registered.incoming,List.mem_cons,List.not_mem_nil,
    or_false] at mem <;> rcases mem with rfl | rfl
  all_goals first | exact ⟨rfl,rfl⟩ | exact False.elim ((by decide +kernel : ¬ _) pos)


theorem layoutImage (e : Entry os l a) :
    Quic.Layout.X86_64.memoryImage a.child.actualEntry (child l.actualEntry a.cpu).mem =
      Quic.Layout.Registered.x86Image := by
  have frame := (preSafe13 e).image e.layout
  unfold Quic.Layout.X86_64.memoryImage
  apply List.ext_getElem
  · simp
  · intro i h hi
    rw [List.getElem_map,List.getElem_range]
    have bytes := frame (by
      intro j hj hit
      apply frameApart e (r := (buffers l a).child os.profile) (by simp) _ (scratchIn hit)
      have valid := e.geometry.layoutValid
      rw [embedded e] at valid ⊢
      exact inside valid hj) i hi
    exact congrArg UInt8.ofBitVec bytes

theorem layoutLink (e : Entry os l a) :
    Quic.Layout.Registered.LinkedCall os.profile a.child (child l.actualEntry a.cpu).mem.read
      (fun v n => ∀ i, i < n → a.executable (v + BitVec.ofNat 64 i)) ⟨work a.cpu + 56,32⟩ := by
  obtain ⟨target,site,mem,pos,valid,exe,sep,img⟩ := e.setup
  refine ⟨target,site,mem,pos,valid,exe,sep,?_⟩
  intro i hi
  refine ((preSafe13 e) _ ?_).trans (img i hi)
  intro hit
  obtain ⟨setupLen,len⟩ := siteLengths e mem pos
  rw [(locations e).2,setupLen] at hit
  rw [len] at hi
  have loc : l.actualEntry+42-BitVec.ofNat 64 40 + BitVec.ofNat 64 i =
      addr l.actualEntry (2+i) := by rw [addr,BitVec.ofNat_add]; bv_omega
  rw [loc] at hit
  exact frameApart e (r := (buffers l a).code os.profile) (by simp) _
    (scratchIn hit) (textAt e (by omega))

theorem stackOffset (e : Entry os l a) {d i : Nat} (h : d+i < 144) :
    (scratch a.cpu).Contains (addr (work a.cpu) d + BitVec.ofNat 64 i) := by
  rw [addr,BitVec.add_assoc,← BitVec.ofNat_add]
  exact inside (scratchValid e) h

theorem stackPart (e : Entry os l a) {d n : Nat} (h : d+n ≤ 144) :
    (Region.mk (addr (work a.cpu) d) n).Valid ∧
    ∀ v, (Region.mk (addr (work a.cpu) d) n).Contains v → (stack a.cpu).Contains v := by
  have ok := scratchValid e
  have loc : (addr (work a.cpu) d).toNat = (work a.cpu).toNat + d :=
    offset_nat (stackValid e) (d := d) (w := 1) (by change d+1 ≤ 152; omega) (by decide)
  change (work a.cpu).toNat + 144 ≤ 2^64 at ok
  simp only [Region.Valid,Region.Contains,stack]
  constructor
  · omega
  · intro v hv; constructor <;> omega

theorem stackAlignment (e : Entry os l a) : (work a.cpu).toNat % 16 = 8 := by
  have room : 144 ≤ a.cpu.regs.rsp.toNat := by
    have h := e.geometry.stackRoom
    cases os <;> exact h
  have align : a.cpu.regs.rsp.toNat % 16 = 8 := by
    have h := e.geometry.align.2.2
    cases os <;> exact h
  rw [work,BitVec.toNat_sub_of_le (show (144 : Val).toNat ≤ a.cpu.regs.rsp.toNat from room)]
  change (a.cpu.regs.rsp.toNat - 144) % 16 = 8
  omega

end Quic.StateSize.X86_64
