import Expected.QuicCertExtsRISCV64Machine
import Proofs.QuicCertExtsRISCV64Children
import Proofs.QuicCertExtsGrants

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (mappedRead)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.DerNext.RISCV64 (afterPrefix midway offsetWord advance frameAdvance)

variable {a : Invocation} {l : Load .linuxRV} {s : RAMMachine} {i : Nat} {j : Site} {bs : List UInt8}

set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

structure Staged (a : Invocation) (s : RAMMachine) (j : Site) (i : Nat) (bs : List UInt8) : Prop where
  pc : s.regs.get? .PC = some a.b.derEntry
  stack : s.regs.get? .x2 = some (a.b.childSP .linuxRV)
  link : s.regs.get? .x1 = some (a.b.resume .linuxRV j)
  frame : PlatformFrame a s
  base : s.regs.get? .x10 = some a.b.base
  count : s.regs.get? .x11 = some (a.b.stage .linuxRV)
  dest : s.regs.get? .x12 = some (a.b.slot .linuxRV 16)
  offset : offsetWord (guest a s) = BitVec.ofNat 64 i
  extent : (guest a s).count = bs.length
  content : DerNext.slice (mappedRead a.physical s) (a.b.base + BitVec.ofNat 64 i) bs.length = bs

theorem prefixPlatform (h : PlatformFrame a s) (j : Site) :
    PlatformFrame a (afterPrefix (a.callee.der j) (guest a s)).machine := by
  have pf : ProtectedFrame a.footprint s (afterPrefix (a.callee.der j) (guest a s)).machine :=
    frame_trans (frameAdvance _ _ .x5 _ _ (by simp [ScratchRegister]))
      (frameAdvance _ _ .x10 _ _ (by simp [ScratchRegister]))
  exact ⟨fun r hr => (h.regs r hr).trans (pf.1 r (fun x => hr (.inl (.inl x)))),
    h.ram,h.retains⟩

theorem derWord (g : Geometry .linuxRV a.b) {k : Nat} (hk : k < 3) :
    canWrite a.b (DerNext.address (a.b.slot .linuxRV 16) (8*k)) 8 := by
  refine ⟨.inr (.inr (.inr rfl)),?_,.inr (g.derWrite hk)⟩
  have pos := g.stageOffset (off := 16+8*k) (by omega)
  rw [Buffers.slot,BitVec.ofNat_add,←BitVec.add_assoc] at pos
  rw [show (DerNext.address (a.b.slot .linuxRV 16) (8*k)).toNat = _ from pos]
  have := g.facts.alignment
  omega

theorem safeDerWord (e : Loaded l a) (k : Nat) (hk : k < 3) (n : Nat) (hn : n < 8) :
    ¬ protectedStage a (DerNext.address
      (a.physical (DerNext.address (a.b.slot .linuxRV 16) (8*k))) n).toNat := by
  have g := e.geometry
  have write := derWord (a := a) g hk
  rw [show DerNext.address _ n = _ from (e.writeLinear _ _ write n hn).symm]
  rintro (bad | ⟨m,hm,eq⟩)
  · exact e.writesApart _ _ write n hn bad
  have same := e.writeInjective _ _ _ write n hn (BitVec.eq_of_toNat_eq eq)
  have pos := g.stageOffset (off := 16+8*k+n) (by omega)
  simp only [Buffers.slot,BitVec.ofNat_add,←BitVec.add_assoc] at pos
  have x := congrArg BitVec.toNat same
  unfold DerNext.address Buffers.slot at x
  rw [pos] at x
  have y := g.stageOffset (off := m) (by omega)
  unfold Buffers.slot at y
  omega

theorem stageRead (e : Loaded l a) (h : PlatformFrame a s) {v n} (r : canRead a.b v n) :
    Quic.DerNext.RISCV64.ReadGrant (mapping a s) s v n := by
  obtain ⟨ta,rd,unmask,_⟩ := e.reads s h v n r
  exact ⟨unmask,⟨⟨_,ta,rd⟩⟩⟩

theorem stagedEntry (e : Loaded l a) (w : Within a.b i bs.length) (h : Staged a s j i bs) :
    Quic.DerNext.RISCV64.alignedKey (a.callee.der j) (guest a s) = derKey .linuxRV a.b j i bs ∧
    Quic.DerNext.RISCV64.AlignedLoaded (a.callee.der j) (guest a s) := by
  have r := e.link
  have g := e.geometry
  have key : Quic.DerNext.RISCV64.alignedKey (a.callee.der j) (guest a s) =
      derKey .linuxRV a.b j i bs := by
    change (⟨(a.callee.der j).actualEntry,a.b.base + offsetWord (guest a s),a.b.stage .linuxRV,
      a.b.slot .linuxRV 16,a.b.childSP .linuxRV,DerNext.callReturn (a.callee.der j),
      DerNext.slice (mappedRead a.physical s) (a.b.base + offsetWord (guest a s))
        (guest a s).count⟩ : DerNext.Public) = _
    rw [←r.child j,r.resume,h.offset,h.extent,h.content]
    rfl
  have aligned : a.b.derEntry.toNat % 4 = 0 :=
    e.aligned (a.b.parser .linuxRV) (by simp [Buffers.images])
  obtain ⟨misa,sup,cfg,mode,_⟩ := e.live s h.frame
  obtain ⟨st,tm,ms,mprv,tr⟩ := e.translation s h.frame.regs
  refine ⟨key,r.identity j,h.pc.trans (congrArg some (r.child j)),?_,h.base,h.count,misa,mode,
    ⟨st,ms,mprv⟩,⟨tm,tr⟩,sup,cfg,?_,?_,e.stablePrefix s h.frame j,?_,?_⟩
  · rw [←r.child]; exact aligned
  · rw [←r.child]; exact e.prefixFetch s h.frame
  · apply stageRead e h.frame
    refine ⟨.inr (.inr (.inr rfl)),?_,.inr (.inr
      (g.slotInside (off := 8) (n := 8) (by decide) (by decide)).2)⟩
    change (a.b.slot .linuxRV 8).toNat % 8 = 0
    rw [g.stageOffset (by decide)]
    have := g.facts.alignment
    omega
  · rw [key,h.offset]
    exact ⟨a.b.extent,g.derAligned j bs w,fun k hi =>
      stageRead e h.frame ⟨.inl rfl,Nat.mod_one _,.inr (.inl (g.windowRead hi))⟩⟩
  obtain ⟨sub,entry,member,pc,call⟩ := r.sub g j
  have ret : DerNext.callReturn sub = a.b.resume .linuxRV j :=
    (congrArg (fun x => x + BitVec.ofNat 64 4) call).trans (r.resume j)
  let u := afterPrefix (a.callee.der j) (guest a s)
  have lower : Quic.DerNext.RISCV64.key sub u = DerNext.suffixKey .linuxRV (derKey .linuxRV a.b j i bs) := by
    rw [←key]
    unfold Quic.DerNext.RISCV64.alignedKey Quic.DerNext.RISCV64.key DerNext.suffixKey u
    rw [pc,←r.child j]
    simp only [DerNext.callReturn,call]
  have f : PlatformFrame a u.machine := prefixPlatform h.frame j
  obtain ⟨mi,sv,cf,md,_⟩ := e.live _ f
  obtain ⟨st',tm',ms',mp',tr'⟩ := e.translation _ f.regs
  have bound : (offsetWord (guest a s)).toNat + (guest a s).count ≤ a.b.extent := by
    rw [h.offset,h.extent,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := w.stop; omega)]
    exact w.fits
  refine ⟨sub,by rw [pc,←r.child j]; rfl,call,⟨entry,member⟩,?_,?_,?_,?_,?_,?_,?_,md,
    ⟨st',ms',mp'⟩,⟨tm',tr'⟩,mi,sv,cf,?_,g.facts.aligned,?_,trivial,?_,?_,?_,?_,
    fun k hk => e.words _ f _ (derWord (a := a) g hk),
    e.stableStage s h.frame j sub pc bound,e.stableWrite s h.frame j sub pc bound,
    fun k hk => e.writeLinear _ _ (derWord (a := a) g hk),safeDerWord e,?_⟩
  · rw [lower]; exact g.derCall j bs w
  · rw [pc,r.child j]
    simp [afterPrefix,advance,put,DerNext.prefixSize]
  · rw [ret]
    simpa [afterPrefix,midway,advance,put,Std.ExtDHashMap.get?_insert,guest] using h.link
  · simpa [afterPrefix,midway,advance,put,Std.ExtDHashMap.get?_insert,guest] using h.stack
  · simp [afterPrefix,advance,put,Std.ExtDHashMap.get?_insert]
  · simpa [afterPrefix,midway,advance,put,Std.ExtDHashMap.get?_insert,guest] using h.count
  · simpa [afterPrefix,midway,advance,put,Std.ExtDHashMap.get?_insert,guest] using h.dest
  · rw [pc]
    have pos : (DerNext.address a.b.derEntry 8).toNat = a.b.derEntry.toNat + 8 :=
      HeapAlloc.Registered.offset_nat g.parserValid (d := 8) (w := 1) (by change 8+1 ≤ 8+160; decide) (by decide)
    change (DerNext.address a.b.derEntry 8).toNat % 4 = 0
    rw [pos]
    omega
  · rw [ret]
    have even : a.b.entry.toNat % 4 = 0 := e.aligned _ List.mem_cons_self
    have even' : a.b.entry.toNat % 2 = 0 := by omega
    unfold Buffers.resume
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),Nat.add_mod,even']
    cases j <;> decide +kernel
  · rw [pc,ret]; exact g.returnOutside j
  · rw [pc]; exact e.parserFetch _ f
  · exact stageRead e f ⟨.inr (.inr (.inr rfl)),g.facts.alignment,.inr (.inr g.countInside)⟩
  · change ∀ k < (guest a s).count, Quic.DerNext.RISCV64.ReadGrant (mapping a u.machine) u.machine
      (DerNext.address (a.b.base + offsetWord (guest a s)) k) 1
    rw [h.offset,h.extent]
    exact fun k hk => stageRead e f ⟨.inl rfl,Nat.mod_one _,.inr (.inl (g.borrowRead w hk))⟩
  · intro v k hk n hn eq
    have write := derWord (a := a) g hk
    exact (e.writeInjective _ _ _ write n hn ((e.writeLinear _ _ write n hn).trans eq.symm)).symm

end Quic.CertExts.RISCV64
