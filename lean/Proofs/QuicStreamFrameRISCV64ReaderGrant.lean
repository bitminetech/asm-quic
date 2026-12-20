import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64ReaderLive

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

open Quic.Put24.Contract (Profile)
variable {fit : representable a.b.q}

theorem AtReader.granted (h : AtReader a fit s) (e : Loaded l a) (z : ReaderImage a)
    (reach : reachesReader a.b.q fit) :
    StreamRead.RISCV64.Loaded (a.calls (readerSite .linuxRV)) (readerState a s) := by
  have g := e.geometry
  let d := a.calls (readerSite .linuxRV)
  let guest := readerState a s
  let key := StreamRead.RISCV64.key d guest
  have eq : key = readerKey .linuxRV a.b fit := h.key e
  obtain ⟨linked,site,target,resumePC⟩ := readerCoordinates e.incoming.1 e.located e.link
  have geometry : StreamRead.Geometry .linuxRV key := by
    rw [eq];exact g.readerGeometry fit z.text.valid z.text.output z.text.separate
  have borrowed : StreamRead.Borrowed .linuxRV key guest.outside :=
    ⟨by simp [guest,readerState],by simp [guest,readerState]⟩
  have arena : key.values.arenaExtent = guest.arenaExtent := by rw [eq];rfl
  have dst : key.values.destinationExtent = guest.dstExtent := by rw [eq];rfl
  have loan : StreamRead.Provenance key (StreamRead.RISCV64.read64 guest)
      guest.publicHeader guest.payloadLoan := by
    rw [eq]
    have same := h.setup.bank.headers (fit := fit) g
      (prior := fun v => mappedBytes (mapping a a.initial) v 8)
      (live := fun v => mappedBytes (mapping a s) v 8)
      (fun _ ok => mappedWord ok rfl)
      (fun _ ok => mappedWord ok rfl)
    exact same.transfer (e.ownership fit reach)
  have f := h.frame.platform
  have pc := h.pc.trans (congrArg some target.symm)
  have regs : ∀ r ∈ [Register.x2,.x10,.x11,.x12,.x13,.x14], (s.regs.get? r).isSome := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
    · exact congrArg Option.isSome h.sp
    · exact congrArg Option.isSome (show s.regs.get? .x10 = some _ from h.arg0)
    · exact congrArg Option.isSome (show s.regs.get? .x11 = some _ from h.arg1)
    · exact congrArg Option.isSome (show s.regs.get? .x12 = some _ from h.arg2)
    · exact congrArg Option.isSome (show s.regs.get? .x13 = some _ from h.arg3)
    · exact congrArg Option.isSome (show s.regs.get? .x14 = some _ from h.arg4)
  have sp : (StreamRead.RISCV64.reg s .x2).toNat%16 = 0 := by
    simp only [StreamRead.RISCV64.reg,h.sp,Option.getD_some,childSP,g.nested_aligned]
    rfl
  have align : (StreamRead.continuation d).toNat%2 = 0 := by
    unfold d
    rw [resumePC,g.readerPC]
    have := e.aligned
    change (a.b.entry.toNat + 234)%2 = 0
    omega
  have ret := e.executable _ g.resumeInside
  rw [← resumePC] at ret
  obtain ⟨misa,se,me,user,_⟩ := e.live s f
  obtain ⟨bits,_,sr,mp,_⟩ := e.translation s f.regs
  have mode (u : RAMMachine) (same : ControlsAgree s u) :
      ∃ mode, (translationMode .User).run u = .ok mode u := by
    obtain ⟨_,mode,_,_,run⟩ := e.translation u
      (fun r nr => (f.regs r nr).trans (same r (fun q => nr (.inl (.inl q)))))
    exact ⟨mode,run⟩
  have code (i : Nat) (hi : i < StreamRead.RISCV64.fetchBytes.length) :
      mappedRead a.physical s (StreamRead.address d.actualEntry i) = StreamRead.RISCV64.fetchBytes[i]! ∧
        readerFoot a (a.physical (StreamRead.address d.actualEntry i)).toNat := by
    unfold d
    rw [target]
    obtain ⟨image,held⟩ := z.image i hi
    refine ⟨?_,.inl held⟩
    rw [mappedRead,← f.ram _ held]
    exact image
  have toRead (v : Address) (w : Nat) (ok : StreamRead.RISCV64.ReadScope key v w) :
      canRead a.b v w := by
    rw [eq] at ok
    obtain ⟨width,r,mem,hit⟩ := ok
    refine ⟨?_,?_,g.readerRead mem hit⟩
    · rcases width with ⟨rfl,_⟩|rfl <;> decide
    · rcases width with ⟨rfl,al⟩|rfl
      · exact al
      · exact Nat.mod_one _
  have protectedData (v : Address) (w : Nat) (ok : StreamRead.RISCV64.ReadScope key v w)
      (i : Nat) (hi : i < w) : readerFoot a (a.physical (StreamRead.address v i)).toNat := by
    rw [eq] at ok geometry
    obtain ⟨_,r,mem,hit⟩ := ok
    have valid := geometry.validReads r (List.mem_cons_of_mem _ mem)
    rcases g.readerByte mem (offset_in valid hit hi) with state|slot|stack
    · exact .inl (e.protectedCode _ (.inr (.inl state)))
    · exact .inl (e.protectedCode _ (.inr (.inr (.inl slot))))
    · exact .inr ⟨_,stack,rfl⟩
  have wire (v : Address) (hit : (StreamRead.destinationRegion key).Contains v) :
      a.b.wire.Contains v := by rw [eq] at hit;exact hit
  have byte (v : Address) (hit : (StreamRead.destinationRegion key).Contains v) :
      canWrite a.b v 1 := by
    rw [eq] at hit
    exact ⟨by decide,Nat.mod_one _,readerWrite hit⟩
  have unique (v : Address) (hit : (StreamRead.destinationRegion key).Contains v) (q : Address)
      (alias : a.physical v = a.physical q) : v = q := by
    simpa using e.writeInjective v q 1 (byte v hit) 0 (by decide) (by simpa using alias)
  have apart (v : Address) (hit : (StreamRead.destinationRegion key).Contains v) :
      ¬ readerFoot a (a.physical v).toNat := by
    rintro (held|⟨u,stack,same⟩)
    · exact e.writesApart _ _ (byte v hit) 0 (by decide) (by simpa using held)
    · have eqv := unique v hit u (BitVec.eq_of_toNat_eq same.symm)
      exact g.wireStack v (wire v hit) (eqv.symm ▸ stack)
  have entryAlign : d.actualEntry.toNat%4 = 0 := by unfold d;rw [target];exact z.aligned
  refine ⟨linked,site,pc,h.link,regs,geometry,borrowed,arena,dst,loan,entryAlign,align,sp,ret,
    misa,se,me,user,⟨_,sr,mp⟩,mode,code,?_,?_,protectedData,?_,apart,unique⟩
  · intro m stable i mem
    rw [target]
    exact z.fetch s f m stable i mem
  · exact fun m stable v w ok => z.read s f m stable v w (toRead v w ok)
  · exact fun m stable v hit => z.write s f m stable v (wire v hit)

end Quic.StreamFrame.RISCV64
