import Requirements.QuicHpMask

namespace Quic.HpMask

abbrev ByteModel := Address → UInt8

def readBlock (read : ByteModel) (base : Address) : Vector UInt8 16 :=
  Vector.ofFn fun i => read (base + BitVec.ofNat 64 i.val)

structure CtrEntry where
  call : CtrCall
  sp : Address
  read : ByteModel
  /-- ABI nonvolatile register values, in the target ABI's order. -/
  saved : List Address

structure CtrExit where
  pc : Address
  sp : Address
  status : Address
  read : ByteModel
  saved : List Address

inductive Access where
  | read (region : Region)
  | write (region : Region)
  deriving DecidableEq

structure Observation where
  pc : Address
  nextPC : Address
  access : List Access
  deriving DecidableEq

def loadLittle (get : ByteModel) (base : Address) : Nat :=
  (List.range 8).foldl (fun n i => n + (get (base + BitVec.ofNat 64 i)).toNat * 256 ^ i) 0

def Profile.calleeStack (profile : Profile) (s : CtrEntry) : Region :=
  ⟨s.sp - BitVec.ofNat 64 (profile.ctrStack - profile.stackAbove), profile.ctrStack⟩

/-- The public call setup for the fixed one-block instance. The x86 return
address is already in the top eight bytes of the callee's stack. -/
def CtrReady (profile : Profile) (slide : Address) (s : CtrEntry) : Prop :=
  s.call.target = slide + profile.ctr ∧ s.call.wellFormed ∧
  s.sp.toNat % 16 = profile.stackAbove ∧
  profile.ctrStack - profile.stackAbove ≤ s.sp.toNat ∧
  s.sp.toNat + profile.stackAbove ≤ 2^64 ∧
  (profile.calleeStack s).disjoint s.call.key ∧
  (profile.calleeStack s).disjoint s.call.counter ∧
  (profile.calleeStack s).disjoint s.call.input ∧
  (profile.calleeStack s).disjoint s.call.output ∧
  loadLittle s.read s.call.input.address = 40 ∧
  loadLittle s.read (s.call.input.address + 8) = 24 ∧
  loadLittle s.read (s.call.input.address + 16) = 16 ∧
  loadLittle s.read s.call.output.address = 40

def CtrReturns (profile : Profile) (s : CtrEntry) (t : CtrExit) : Prop :=
  let output := s.call.output.address
  t.pc = s.call.resume ∧
  t.sp = s.sp + BitVec.ofNat 64 profile.stackAbove ∧
  t.status = 0 ∧ t.saved = s.saved ∧
  loadLittle t.read output = 40 ∧
  loadLittle t.read (output + 8) = 24 ∧
  loadLittle t.read (output + 16) = 16 ∧
  readBlock t.read (output + 24) =
    firstCtrBlock (readBlock s.read s.call.key.address)
      (readBlock s.read s.call.counter.address) (readBlock s.read (s.call.input.address + 24)) ∧
  ∀ a, ¬s.call.output.fits ⟨a, 1⟩ → ¬(profile.calleeStack s).fits ⟨a, 1⟩ →
    t.read a = s.read a

/-- The trusted deployment projects the execution relation for the actual
linked crypto_aes128_ctr and pairs it with its audited code regions, memory
permissions and host configuration. The projection covers every architectural
observation and excludes OS events, callbacks and publications. -/
structure CtrGuarantee (profile : Profile) (slide : Address)
    (code : List Region) (exec : CtrEntry → List Observation → CtrExit → Prop) : Prop where
  finishes : ∀ s, CtrReady profile slide s → ∃ trace t, exec s trace t
  result : ∀ s trace t, CtrReady profile slide s → exec s trace t → CtrReturns profile s t
  bounded : ∀ s trace t, CtrReady profile slide s → exec s trace t → trace.length ≤ 100000
  footprint : ∀ s trace t, CtrReady profile slide s → exec s trace t →
    ∀ event ∈ trace, (∃ r ∈ code, r.fits ⟨event.pc, 1⟩) ∧
      ∀ access ∈ event.access, match access with
      | .read r => s.call.key.fits r ∨ s.call.counter.fits r ∨ s.call.input.fits r ∨
          s.call.output.fits r ∨ (profile.calleeStack s).fits r ∨ ∃ block ∈ code, block.fits r
      | .write r => s.call.output.fits r ∨
          (⟨(profile.calleeStack s).address, profile.ctrStack - profile.stackAbove⟩ : Region).fits r
  independent : ∀ s u a b t v, CtrReady profile slide s → CtrReady profile slide u →
    s.call = u.call → s.sp = u.sp → exec s a t → exec u b v → a = b

end Quic.HpMask
