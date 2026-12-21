import Proofs.QuicFramesOutRISCV64AtApp
import Proofs.QuicAppFramesAccess

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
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

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {q : Quic.FramesOut.State} {d : AppMap .linuxRV}

abbrev appArgs (a : Invocation) (d : AppMap .linuxRV) (q : Quic.FramesOut.State) :=
  appBuf .linuxRV a.b q (a.b.entry+850) d.targets

theorem AtApp.lift (h : AtApp a m q s) {u : RAMMachine}
    (f : AppFrames.RISCV64.PlatformFrame (appGuest a d q s) u) : PlatformFrame a u :=
  ⟨fun j hj => (h.frame.regs j hj).trans (f.regs j hj),
    fun i hi => (h.frame.ram i hi).trans (f.ram i (.inl hi)),
    fun i hi => f.retains i (h.frame.retains i hi)⟩

theorem AtApp.write (h : AtApp a m q s) (g : Geometry .linuxRV a.b) {v : Address}
    (ok : AppFrames.RISCV64.canWrite (appArgs a d q) v n) :
    canWrite a.b v n :=
  ⟨ok.1,ok.2.1,g.appWrites (r := a.b.entry+850) (targets := d.targets) h.data.room ok.2.2⟩

theorem AtApp.reserve (h : AtApp a m q s) (e : Loaded l a) (z : AppImage a d) {v : Address}
    (ok : AppFrames.RISCV64.canWrite (appArgs a d q) v n) {i : Nat} (hi : i < n) :
    ¬ appFoot a (a.physical (v+BitVec.ofNat 64 i)).toNat := by
  have grant := h.write (d := d) e.geometry ok
  rintro (outer|⟨x,input,same⟩)
  · exact e.writesApart v n grant i hi outer
  have eq := e.writeInjective v x n grant i hi (BitVec.toNat_inj.mp same.symm)
  subst x
  exact e.geometry.appArgsFixed (r := a.b.entry+850) (targets := d.targets) h.data.room input
    ((e.geometry.appGeometry z.text h.data.room h.data.within.count (appLocation a)).writeByte ok.2.2 hi)

theorem AtApp.wrapper (h : AtApp a m q s) (z : AppImage a d) :
    readsImage (mappedRead a.physical s) (a.b.child .application) (AppFrames.Registered.fetchImage .linuxRV) := by
  intro i hi
  have hit := Quic.StreamOut.Registered.regionByte z.text.valid hi
  have fixed := h.frame.ram _ (z.fixed _ hit)
  rw [← z.wrapper i hi]
  unfold mappedRead
  erw [fixed];rfl

theorem AtApp.entry (h : AtApp a m q s) (e : Loaded l a) (z : AppImage a d) :
    AppFrames.RISCV64.Loaded (a.calls (appSite .linuxRV)) (appGuest a d q s) := by
  have g := e.geometry
  have geom := g.appGeometry z.text h.data.room h.data.within.count (appLocation a)
  have origin : Views (fun v => mappedBytes (mapping a a.initial) v 8) (bytes a a.initial) := (fun _ fit => mappedWord fit rfl)
  have actual : Views (fun v => mappedBytes (mapping a s) v 8) (bytes a s) := (fun _ fit => mappedWord fit rfl)
  have fields := h.bank.appInputs (r := a.b.entry+850) (targets := d.targets)
    g h.data e.fields origin actual h.fixed h.unseen
  have loans := e.ownership.appTransfer (q := q) (r := a.b.entry+850) (targets := d.targets)
    g origin actual (h.data.appStable g h.bank)
  have write {v : Address} {n : Nat} (ok : AppFrames.RISCV64.canWrite (appArgs a d q) v n) :=
    h.write (d := d) g ok
  refine ⟨rfl,z.link,appLocated e z,geom,h.pc,h.sp,h.link,h.arena,h.request,h.packet,h.output,h.report,
    fields,loans,
    fun j hj => h.frame.present _ hj (e.registers _ hj),h.linked d e,z.aligned,?_,h.wrapper z,
    z.executable,?_,?_,fun u f => e.live u (h.lift f),?_,
    fun v x n ok => e.writeInjective v x n (write ok),
    fun v n ok => e.writeLinear v n (write ok),
    fun _ _ ok _ hi => h.reserve e z ok hi,?_,
    fun u f v n ok => e.stores u (h.lift f) v n (write ok),
    fun u f v ok => e.words u (h.lift f) v (write ok),
    fun u f v ok => e.byteStores u (h.lift f) v (write ok),
    fun u f => z.fetch u (h.lift f)⟩
  · change Sail.BitVec.access (a.b.entry + 850) 0 = 0#1
    rw [e.located.entry]
    exact address_aligned e 850 (by decide)
  · exact fun v hv => e.readable v (g.appReadable (q := q) (targets := d.targets) (r := a.b.entry+850) hv)
  · intro v live
    rcases live with code|request
    · exact .inl (z.fixed _ code)
    · exact .inr ⟨v,request,rfl⟩
  · intro u kept
    exact e.translation u (fun j hj => (h.frame.regs j hj).trans (kept j hj))
  · intro u f v n ok
    exact e.reads u (h.lift f) v n ⟨ok.1,ok.2.1,g.appReads (q := q)
      (r := a.b.entry+850) (targets := d.targets) ok.2.2⟩

end Quic.FramesOut.RISCV64
