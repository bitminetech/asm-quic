import Requirements.QuicPut16ARM64Contract
import Proofs.QuicPut16ARM64Trace

namespace Quic.Put16.ARM64

/-- This proves the machine-level contract, with the target-profile assumptions
and full section-8 baseline tracked separately. -/
theorem machine_contract : MachineContract := by
  constructor
  · intro base s entry
    refine ⟨execute base s, ?_, expectedState_eq base s entry⟩
    simpa [prefix_complete] using replay_ready base s (ready_from_entry base s entry)
  · exact entry_reference
  · exact entry_memory_frame
  · exact access_grants
  · exact observations_public
  · exact output_depends_only_on_input
  · intro base s
    exact ⟨instruction_projection base s, instruction_projection_complete base s⟩
  · exact no_effect_trace

end Quic.Put16.ARM64
